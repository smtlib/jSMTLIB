package org.smtlib.lsp;

import org.eclipse.lsp4j.Diagnostic;
import org.eclipse.lsp4j.DiagnosticSeverity;
import org.eclipse.lsp4j.Position;
import org.eclipse.lsp4j.Range;
import org.smtlib.ICommand;
import org.smtlib.IPos;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.SMT;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * One run of a solver on a document's text, as {@code jsmtlib --text <document> <options>} would run it,
 * with all output captured: the transcript, the answers to check-sat commands, and the errors as
 * diagnostics. {@link #cancel} stops the solver from another thread.
 */
public final class SolverRunner {

    /** One line of a run's transcript; line is the 0-based line of the command it belongs to, or -1 */
    public record Entry(int line, String kind, String text) {}

    /** The outcome of a run */
    public record Result(String solver, int exitCode, String status, List<Entry> transcript,
            Map<Integer, String> answers, List<Diagnostic> diagnostics, boolean cancelled) {}

    private final RunningSMT smt = new RunningSMT();
    private volatile boolean cancelled = false;
    /** Told the number of check-sat commands answered so far, after each one */
    private final java.util.function.IntConsumer onAnswer;

    public SolverRunner() {
        this(n -> { });
    }

    /** A runner that tells onAnswer the number of check-sat commands answered, after each one */
    public SolverRunner(java.util.function.IntConsumer onAnswer) {
        this.onAnswer = onAnswer;
    }

    /** Runs the text with the given jSMTLIB arguments (already checked) */
    public Result run(String uri, String text, List<String> args) throws ServerConfiguration.ConfigurationException {
        Collector collector = new Collector();
        ServerConfiguration.configure(smt, args, collector);
        SMT.Configuration c = smt.smtConfig;
        String solver = c.solvername;
        String source = "jsmtlib:" + solver;
        c.text = text;
        c.files = new ArrayList<>(List.of(uri));
        int exitCode;
        try {
            exitCode = smt.exec();
        } catch (RuntimeException | StackOverflowError e) {
            if (!cancelled) {
                ServerLog.serverLog("internal error running " + solver + " on " + uri + ": " + e);
                collector.entries.add(new Entry(-1, "error", "jSMTLIB internal error: " + e));
            }
            exitCode = 2;
        }
        IResponse status = smt.checkSatStatus;
        List<Diagnostic> diagnostics = new ArrayList<>();
        for (Collector.Error e : collector.errors) {
            diagnostics.add(new Diagnostic(e.range, e.message, DiagnosticSeverity.Error, source));
        }
        return new Result(solver, exitCode, status == null ? null : status.toString(),
                List.copyOf(collector.entries), Map.copyOf(collector.answers), diagnostics, cancelled);
    }

    /** Stops the run's solver, if it is running */
    public void cancel() {
        cancelled = true;
        ISolver s = smt.running;
        if (s != null) {
            try {
                s.forceExit();
            } catch (RuntimeException e) {
                ServerLog.serverLog("stopping the solver: " + e);
            }
        }
    }

    /** Records the command each response belongs to, and the solver it started */
    private final class RunningSMT extends SMT {
        volatile ISolver running;
        ICommand reporting;
        int answered = 0;

        @Override
        public ISolver startSolver(SMT.Configuration config, String solvername, String executable) {
            if (cancelled) return null;
            running = super.startSolver(config, solvername, executable);
            if (cancelled && running != null) running.forceExit();
            return running;
        }

        @Override
        protected boolean report(ICommand command, IResponse result) {
            reporting = command;
            try {
                return super.report(command, result);
            } finally {
                reporting = null;
                if (isCheckSat(command)) onAnswer.accept(++answered);
            }
        }

        int reportingLine() {
            return reporting == null ? -1 : line(reporting.pos());
        }
    }

    private static int line(IPos pos) {
        return pos == null || pos.source() == null ? -1 : PositionUtils.toRange(pos).getStart().getLine();
    }

    /** Collects the transcript, answers and errors from the log */
    private final class Collector extends LogAdapter {
        record Error(Range range, String message) {}

        final List<Entry> entries = new ArrayList<>();
        final Map<Integer, String> answers = new LinkedHashMap<>();
        final List<Error> errors = new ArrayList<>();

        @Override
        public void logOut(String msg) {
            entries.add(new Entry(smt.reportingLine(), "output", msg));
        }

        @Override
        public void logOutNoln(String msg) {
            logOut(msg);
        }

        @Override
        public void logOut(IResponse result) {
            String text = smt.smtConfig.defaultPrinter.toString(result);
            int line = smt.reportingLine();
            entries.add(new Entry(line, "response", text));
            if (isCheckSat(smt.reporting)) answers.put(line, text);
        }

        @Override
        public void logError(String msg) {
            entries.add(new Entry(smt.reportingLine(), "error", msg));
            errors.add(new Error(new Range(new Position(0, 0), new Position(0, 0)), msg));
        }

        @Override
        public void logError(IResponse.IError result) {
            IPos pos = result.pos() != null ? result.pos() : smt.reporting == null ? null : smt.reporting.pos();
            int line = pos != null ? line(pos) : smt.reportingLine();
            entries.add(new Entry(line, "error", result.errorMsg()));
            if (isCheckSat(smt.reporting)) answers.put(smt.reportingLine(), "error");
            Range range = pos == null || pos.source() == null ? new Range(new Position(0, 0), new Position(0, 0))
                    : PositionUtils.toRange(pos);
            errors.add(new Error(range, result.errorMsg()));
        }

        @Override
        public void logDiag(String msg) {
            entries.add(new Entry(smt.reportingLine(), "diagnostic", msg));
        }
    }

    static boolean isCheckSat(ICommand cmd) {
        return cmd instanceof ICommand.Icheck_sat || cmd instanceof ICommand.Icheck_sat_assuming;
    }
}
