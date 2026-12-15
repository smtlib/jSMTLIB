package org.smtlib.lsp;

import org.eclipse.lsp4j.Diagnostic;
import org.eclipse.lsp4j.DiagnosticSeverity;
import org.eclipse.lsp4j.Position;
import org.eclipse.lsp4j.Range;
import org.smtlib.IAttributeValue;
import org.smtlib.ICommand;
import org.smtlib.IExpr.IKeyword;
import org.smtlib.IPos;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.SMT;
import org.smtlib.Utils;
import org.smtlib.solvers.Solver_test;

import java.util.ArrayList;
import java.util.List;

/**
 * Checks a document as {@code jsmtlib --solver test} does, under the server's configuration, and turns
 * what jSMTLIB reports into diagnostics: errors and warnings, each at the position it concerns if it has one,
 * otherwise on the command being executed.
 */
public final class Checker {

    /** The source named in the diagnostics */
    public static final String SOURCE = "smtlib";

    private Checker() {}

    /** The diagnostics for the text, and the index of its symbols */
    public record Checked(List<Diagnostic> diagnostics, SymbolIndex index) {}

    /** The diagnostics for the given text, checked with the given jSMTLIB arguments */
    public static List<Diagnostic> check(String uri, String text, List<String> args)
            throws ServerConfiguration.ConfigurationException {
        return checkAndIndex(uri, text, args).diagnostics();
    }

    /** The diagnostics for the given text, checked with the given jSMTLIB arguments, and its symbols */
    public static Checked checkAndIndex(String uri, String text, List<String> args)
            throws ServerConfiguration.ConfigurationException {
        CheckingSMT smt = new CheckingSMT();
        Collector collector = new Collector(smt);
        ServerConfiguration.configure(smt, args, collector);
        SMT.Configuration c = smt.smtConfig;
        c.solvername = Utils.TEST_SOLVER;
        c.executable = null;
        c.abort = false;
        c.pipeline = false;
        c.print = null;
        c.echo = false;
        c.verbose = 0;
        // a failed declaration is read from the nodes its ErrorCommand keeps (FailedDeclarations)
        c.sourceTokens = true;
        c.text = text;
        c.files = new ArrayList<>(List.of(uri));
        try {
            smt.exec();
        } catch (RuntimeException | StackOverflowError e) {
            ServerLog.serverLog("internal error checking " + uri + ": " + e);
            collector.add("jSMTLIB internal error while checking: " + e, DiagnosticSeverity.Error, null);
        }
        SymbolIndex index = smt.checker == null || smt.checker.index == null ? SymbolIndex.empty() : smt.checker.index;
        if (smt.checker != null) index.addTheorySymbols(smt.checker.symbolTable());
        return new Checked(collector.diagnostics, index);
    }

    /** Runs the commands on a {@link CheckingSolver} */
    private static final class CheckingSMT extends SMT {
        CheckingSolver checker;

        @Override
        public ISolver startSolver(SMT.Configuration config, String solvername, String executable) {
            checker = new CheckingSolver(config);
            IResponse r = checker.start();
            if (r.isError()) {
                error(solvername + " failed to start: " + ((IResponse.IError) r).errorMsg());
                return null;
            }
            return checker;
        }

        @Override
        protected void commandFailed(ICommand failed) {
            if (checker != null) checker.declareHeader(failed);
        }
    }

    /**
     * The test solver, recording the command it is executing (to place warnings) and ignoring the output
     * channel options, so that checking never writes files.
     */
    private static final class CheckingSolver extends Solver_test {
        ICommand current;
        SymbolIndex index;

        CheckingSolver(SMT.Configuration config) {
            super(config, null);
        }

        @Override
        public IResponse execute(ICommand cmd) {
            current = cmd;
            try {
                IResponse r = super.execute(cmd);
                if (r.isError()) {
                    declareHeader(cmd);
                } else if (cmd.pos() != null) {
                    if (index == null) index = new SymbolIndex(cmd.pos().source());
                    index.add(cmd);
                }
                return r;
            } finally {
                current = null;
            }
        }

        /** A failed declaration declares as much of it as is understood (#262) */
        void declareHeader(ICommand failed) {
            for (ICommand declared : FailedDeclarations.declare(this, isGlobal(), failed)) {
                if (failed.pos() != null) {
                    if (index == null) index = new SymbolIndex(failed.pos().source());
                    index.add(declared);
                }
            }
        }

        @Override
        public IResponse set_option(IKeyword key, IAttributeValue value) {
            Utils.requireOptionValue(key, value);
            String option = key.value();
            if (Utils.REGULAR_OUTPUT_CHANNEL.equals(option) || Utils.DIAGNOSTIC_OUTPUT_CHANNEL.equals(option)) {
                return smtConfig.responseFactory.success();
            }
            return super.set_option(key, value);
        }
    }

    /** Turns log messages into diagnostics */
    private static final class Collector extends LogAdapter {
        final CheckingSMT smt;
        final List<Diagnostic> diagnostics = new ArrayList<>();

        Collector(CheckingSMT smt) {
            this.smt = smt;
        }

        void add(String message, DiagnosticSeverity severity, Range range) {
            if (range == null) range = currentCommandRange();
            diagnostics.add(new Diagnostic(range, message, severity, SOURCE));
        }

        /** The range of the command being executed, or the start of the document */
        Range currentCommandRange() {
            ICommand cmd = smt.checker == null ? null : smt.checker.current;
            if (cmd != null && cmd.pos() != null) return PositionUtils.toRange(cmd.pos());
            return new Range(new Position(0, 0), new Position(0, 0));
        }

        @Override
        public void logError(String msg) {
            add(msg, DiagnosticSeverity.Error, null);
        }

        @Override
        public void logError(IResponse.IError result) {
            Range range = result.pos() == null ? null : PositionUtils.toRange(result.pos());
            add(result.errorMsg(), DiagnosticSeverity.Error, range);
        }

        @Override
        public void logWarning(IPos pos, String msg) {
            add(msg, DiagnosticSeverity.Warning, pos == null ? null : PositionUtils.toRange(pos));
        }
    }
}
