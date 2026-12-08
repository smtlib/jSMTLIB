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
 * diagnostics. {@link #cancel} stops the solver from another thread. A runner that keeps its solver
 * (a session) answers further commands with {@link #query} until {@link #close}.
 */
public final class SolverRunner {

    /** One line of a run's transcript; line is the 0-based line of the command it belongs to, or -1 */
    public record Entry(int line, String kind, String text) {}

    /** The outcome of a run */
    public record Result(String solver, int exitCode, String status, List<Entry> transcript,
            Map<Integer, String> answers, List<Diagnostic> diagnostics, boolean cancelled,
            List<IResponse> responses) {}

    private final RunningSMT smt = new RunningSMT();
    private volatile boolean cancelled = false;
    /** Told the number of check-sat commands answered so far, after each one */
    private final java.util.function.IntConsumer onAnswer;
    /** Whether the solver is kept after the run, as a session */
    private final boolean keep;
    /** Collects what is logged, for the run or the current query */
    private Collector collector;
    private String solver = "solver";
    /** The text that was run */
    private volatile String runText;
    /** The answer of the last check-sat ("sat", "unsat", ...), while the assertions it concerns are
     *  unchanged; else null */
    private volatile String lastAnswer;
    /** The 0-based line of that check-sat in the text that was run */
    private volatile int lastAnswerLine = -1;
    /** Counts the check-sat answers, so that what is derived from one (a model) can be cached */
    private volatile int answerCount = 0;
    /** Set while a query runs: its check-sat commands answer for the run's last check-sat line */
    private volatile boolean inQuery = false;

    public SolverRunner() {
        this(n -> { }, false);
    }

    /**
     * A runner that tells onAnswer the number of check-sat commands answered, after each one, and keeps
     * its solver after the run if asked
     */
    public SolverRunner(java.util.function.IntConsumer onAnswer, boolean keep) {
        this.onAnswer = onAnswer;
        this.keep = keep;
    }

    /** Runs the text with the given jSMTLIB arguments (already checked) */
    public Result run(String uri, String text, List<String> args) throws ServerConfiguration.ConfigurationException {
        collector = new Collector();
        ServerConfiguration.configure(smt, args, collector);
        SMT.Configuration c = smt.smtConfig;
        solver = c.solvername;
        c.text = text;
        c.files = new ArrayList<>(List.of(uri));
        runText = text;
        smt.keepSolverRunning = keep;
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
        if (cancelled) close();
        return result(exitCode);
    }

    /**
     * Runs SMT-LIB commands on the kept solver (a session), as script commands are run; the result's lines
     * are those of the command text. Null if there is no kept solver.
     */
    public synchronized Result query(String commands) {
        if (!hasSolver()) return null;
        smt.smtConfig.log.removeListener(collector);
        collector = new Collector();
        smt.smtConfig.log.addListener(collector);
        int exitCode;
        inQuery = true;
        try {
            exitCode = smt.submit(commands);
        } catch (RuntimeException | StackOverflowError e) {
            ServerLog.serverLog("internal error in a query to " + solver + ": " + e);
            collector.entries.add(new Entry(-1, "error", "jSMTLIB internal error: " + e));
            exitCode = 2;
        } finally {
            inQuery = false;
        }
        return result(exitCode);
    }

    /** Whether the solver is kept and running */
    public boolean hasSolver() {
        return smt.hasSolver();
    }

    /** Ends the kept solver, if any */
    public void close() {
        smt.cleanup();
    }

    /** The solver's name */
    public String solverName() {
        return solver;
    }

    /** The text that was run */
    public String runText() {
        return runText;
    }

    /** The answer of the last check-sat, while it still applies; else null */
    public String lastAnswer() {
        return lastAnswer;
    }

    /** The number of check-sat commands answered so far, in the run and in queries */
    public int answerCount() {
        return answerCount;
    }

    /** The 0-based line, in the text that was run, of the check-sat whose answer lastAnswer is (for an
     *  answer to a query, the line of the run's last answered check-sat) */
    public int lastAnswerLine() {
        return lastAnswerLine;
    }

    private Result result(int exitCode) {
        String source = "jsmtlib:" + solver;
        // the answer of the last check-sat run here, since jSMTLIB's own status is cleared by later changes
        // to the assertions (a pop); a query without check-sat reports jSMTLIB's status
        String status = null;
        for (String answer : collector.answers.values()) status = answer.equals("error") ? null : answer;
        if (collector.answers.isEmpty() && smt.checkSatStatus != null) status = smt.checkSatStatus.toString();
        List<Diagnostic> diagnostics = new ArrayList<>();
        for (Collector.Error e : collector.errors) {
            diagnostics.add(new Diagnostic(e.range, e.message, DiagnosticSeverity.Error, source));
        }
        return new Result(solver, exitCode, status,
                List.copyOf(collector.entries), Map.copyOf(collector.answers), diagnostics, cancelled,
                List.copyOf(collector.responses));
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
            return super.startSolver(config, solvername, executable);
        }

        /** Recorded before the solver starts, so that cancel stops a start that waits on the solver */
        @Override
        protected void solverCreated(ISolver solver) {
            running = solver;
            if (cancelled) solver.forceExit();
        }

        @Override
        protected boolean report(ICommand command, IResponse result) {
            reporting = command;
            try {
                return super.report(command, result);
            } finally {
                reporting = null;
                if (isCheckSat(command)) {
                    onAnswer.accept(++answered);
                    lastAnswer = result.isError() ? null : smtConfig.defaultPrinter.toString(result);
                    answerCount++;
                    if (!inQuery) lastAnswerLine = line(command.pos());
                } else if (!isInquiry(command)) {
                    lastAnswer = null;   // the assertions the last answer concerns may have changed
                }
            }
        }

        boolean hasSolver() {
            return solver != null;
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
        /** The responses other than success, in order */
        final List<IResponse> responses = new ArrayList<>();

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
            if (!result.isOK()) responses.add(result);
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
            responses.add(result);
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

    /** Whether the command only asks about the solver's state, leaving the assertions unchanged */
    static boolean isInquiry(ICommand cmd) {
        return cmd instanceof ICommand.Iget_value || cmd instanceof ICommand.Iget_model
                || cmd instanceof ICommand.Iget_assignment || cmd instanceof ICommand.Iget_unsat_core
                || cmd instanceof ICommand.Iget_unsat_assumptions || cmd instanceof ICommand.Iget_proof
                || cmd instanceof ICommand.Iget_info || cmd instanceof ICommand.Iget_option
                || cmd instanceof ICommand.Iget_assertions || cmd instanceof ICommand.Iecho
                || cmd instanceof ICommand.Icomment || cmd instanceof ICommand.Iset_info;
    }

    static boolean isCheckSat(ICommand cmd) {
        return cmd instanceof ICommand.Icheck_sat || cmd instanceof ICommand.Icheck_sat_assuming;
    }
}
