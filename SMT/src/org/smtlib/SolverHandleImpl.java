/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import java.util.function.Supplier;

import org.smtlib.ICommand.*;
import org.smtlib.IExpr.IKeyword;
import org.smtlib.IExpr.IStringLiteral;

/** The implementation of {@link SolverHandle} (#260): delegates each command to the adapter, refusing commands
 *  after a cancel or close, and owns the adapter's process. */
final class SolverHandleImpl implements SolverHandle {

    private final SessionImpl session;
    private final ISolver solver;
    private final SMT.Configuration config;
    private final SolverInfo info;
    private volatile boolean cancelled = false;
    private volatile boolean closed = false;
    private volatile boolean exited = false;
    private volatile boolean busy = false;
    /** Set once the handle has ended (closed, exited or cancelled) and left the session */
    private volatile boolean finished = false;
    /** The solver's descendant processes, found before a close or exit ends the solver process itself */
    private volatile List<ProcessHandle> doomed = List.of();

    SolverHandleImpl(SessionImpl session, ISolver solver, SMT.Configuration config, SolverInfo info) {
        this.session = session;
        this.solver = solver;
        this.config = config;
        this.info = info;
    }

    // Process

    /** The adapter's process, or null if it has none (the test solver) or it is not known */
    static /*@Nullable*/ Process process(ISolver solver) {
        if (solver instanceof AbstractSolver a) {
            SolverProcess sp = a.solverProcess;
            if (sp != null) return sp.process;
        }
        return null;
    }

    static boolean processAlive(ISolver solver) {
        Process p = process(solver);
        return p != null && p.isAlive();
    }

    boolean processAlive() {
        return processAlive(solver);
    }

    /** The processes the adapter's process has started; found before it ends, since they are re-parented once
     *  it has */
    static List<ProcessHandle> descendants(ISolver solver) {
        Process p = process(solver);
        return p == null ? List.of() : p.toHandle().descendants().toList();
    }

    /** Ends the adapter's process and every process it started (#257) */
    static void endTree(ISolver solver) {
        endTree(solver, List.of());
    }

    /** As {@link #endTree(ISolver)}, also ending the given processes (descendants found earlier) */
    static void endTree(ISolver solver, List<ProcessHandle> also) {
        endTree(solver, also, true);
    }

    /** As {@link #endTree(ISolver, List)}; the adapter's forceExit only if force (not after an exit that ran) */
    private static void endTree(ISolver solver, List<ProcessHandle> also, boolean force) {
        Process p = process(solver);
        List<ProcessHandle> descendants = descendants(solver);
        if (force) {
            try {
                solver.forceExit();
            } catch (RuntimeException e) {
                // ending anyway
            }
        }
        if (p != null) p.destroyForcibly();
        for (ProcessHandle d : descendants) d.destroyForcibly();
        for (ProcessHandle d : also) d.destroyForcibly();
    }

    void waitForEnd(long millis) {
        Process p = process(solver);
        if (p == null) return;
        try {
            p.waitFor(millis, java.util.concurrent.TimeUnit.MILLISECONDS);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
        }
    }

    // State

    @Override
    public SolverInfo info() {
        return info;
    }

    @Override
    public SmtSession session() {
        return session;
    }

    @Override
    public State state() {
        if (cancelled) return State.CANCELLED;
        if (closed || exited) return State.EXITED;
        Process p = process(solver);
        if (p != null && !p.isAlive()) return State.FAILED;
        return busy ? State.BUSY : State.READY;
    }

    @Override
    public boolean isAlive() {
        Process p = process(solver);
        return p != null ? p.isAlive() : !(cancelled || closed || exited);
    }

    @Override
    public /*@Nullable*/ CheckSatOutcome lastCheckSat() {
        IResponse r = solver.checkSatStatus();
        return r == null ? null : outcomeOf(r);
    }

    @Override
    public CheckSatOutcome outcomeOf(IResponse response) {
        if (cancelled) return CheckSatOutcome.CANCELLED;
        return CheckSatOutcome.of(response, config.responseFactory);
    }

    // Lifecycle

    @Override
    public void cancel() {
        // A close or exit in progress is not finished: cancel ends a solver that does not answer it
        if (cancelled || finished) return;
        cancelled = true;
        endTree(solver, doomed);
        finish();
    }

    @Override
    public void close() {
        if (cancelled || closed || finished) return;
        closed = true;
        doomed = descendants(solver);
        Process p = process(solver);
        boolean exitRan = false;
        if (!exited && isAliveIgnoringFlags()) {
            try {
                exitRan = !solver.exit().isError();
            } catch (RuntimeException e) {
                // ended below
            }
        }
        endAfterExit(p, exitRan);
    }

    /** After an exit (or a close's exit): waits briefly for the process, then ends it and its descendants;
     *  the adapter is also told to end unless the exit ran */
    private void endAfterExit(/*@Nullable*/ Process p, boolean exitRan) {
        if (p != null) {
            try {
                p.waitFor(1000, java.util.concurrent.TimeUnit.MILLISECONDS);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
            }
            p.destroyForcibly();
        }
        endTree(solver, doomed, !exitRan);
        finish();
    }

    private void finish() {
        finished = true;
        if (session != null) session.ended(this);
    }

    private boolean isAliveIgnoringFlags() {
        Process p = process(solver);
        return p == null || p.isAlive();
    }

    /** Runs a command on the adapter, unless the handle has ended; a command a cancel interrupts answers with
     *  an error */
    private IResponse call(Supplier<IResponse> command) {
        if (cancelled) return config.responseFactory.error("the solver was cancelled");
        if (closed || exited) return config.responseFactory.error("the solver has ended");
        busy = true;
        try {
            IResponse r = command.get();
            if (cancelled) return config.responseFactory.error("the solver was cancelled");
            return r;
        } catch (RuntimeException e) {
            if (cancelled) return config.responseFactory.error("the solver was cancelled");
            throw e;
        } finally {
            busy = false;
        }
    }

    // Commands

    @Override
    public IResponse execute(ICommand command) {
        if (!(command instanceof Iexit)) return call(() -> solver.execute(command));
        doomed = descendants(solver);
        Process p = process(solver);
        IResponse r = call(() -> solver.execute(command));
        if (!cancelled && !finished) {
            exited = true;
            endAfterExit(p, !r.isError());
        }
        return r;
    }

    @Override
    public IResponse execute(ICommand.IScript script) {
        List<ICommand> commands = script.commands();
        if (commands == null || commands.stream().noneMatch(c -> c instanceof Iexit)) {
            return call(() -> script.execute(solver));
        }
        doomed = descendants(solver);
        Process p = process(solver);
        IResponse r = call(() -> script.execute(solver));
        // The script stops at its first error, which may come before its exit
        boolean exitRan = solver instanceof AbstractSolver a && p != null ? a.solverProcess == null : !r.isError();
        if (exitRan && !cancelled && !finished) {
            exited = true;
            endAfterExit(p, true);
        } else {
            doomed = List.of();
        }
        return r;
    }

    @Override
    public RunResult run(String text, /*@Nullable*/ String sourceName, boolean stopAtFirstError,
            /*@Nullable*/ CommandListener listener) {
        return run(SessionImpl.parser(config, text, sourceName), stopAtFirstError, listener);
    }

    @Override
    public RunResult run(IParser parser, boolean stopAtFirstError, /*@Nullable*/ CommandListener listener) {
        return run(new CommandSource.Parsed(config, parser), stopAtFirstError, config.abort, pipelines(), listener);
    }

    @Override
    public RunResult run(List<ICommand> commands, boolean stopAtFirstError, /*@Nullable*/ CommandListener listener) {
        for (ICommand c : commands) {
            if (c == null) throw new IllegalArgumentException("a command to run is null");
        }
        return run(new CommandSource.Given(commands), stopAtFirstError, config.abort, pipelines(), listener);
    }

    /** Whether runs pipeline: with the pipeline option, unless the input is interactive */
    private boolean pipelines() {
        return config.pipeline && !config.interactive;
    }

    /** Whether :smt-lib-version may be set now: first, or right after a reset; kept across runs */
    private boolean smtlibVersionAllowed = true;

    /** Whether a command is executing; the CLI's Ctrl-X interrupts it then */
    private volatile boolean executing = false;

    boolean executing() {
        return executing;
    }

    ISolver solver() {
        return solver;
    }

    /** The one command loop (#255), used by the CLI and by every run: parses, validates, executes and reports
     *  each command. Parse and validation errors are logged to the configuration's log (as the parser logs its
     *  own); responses go to the listener. Interactive input (config.interactive) skips the rest of the line
     *  after an error instead of stopping.
     * @param explainStop whether to log why the run stopped at an error (the CLI's --abort)
     * @param pipeline whether to send pipelinable commands without waiting; their responses reach the listener,
     *        in order, as they are read (see Log.hold) */
    RunResult run(CommandSource p, boolean stopAtFirstError, boolean explainStop, boolean pipeline,
            /*@Nullable*/ CommandListener listener) {
        Run run = new Run(listener, stopAtFirstError, explainStop);
        AbstractSolver pipeliner = pipeline && solver instanceof AbstractSolver as ? as : null;
        boolean stopped = false;
        try {
            IResponse result = null;
            ICommand command = null;
            while (!(command instanceof Iexit) && !p.atEnd()) {
                if (cancelled || closed || exited) {
                    // input is left that the ended solver cannot run
                    run.rejected(null, config.responseFactory.error(cancelled ? "the solver was cancelled" : "the solver has ended"));
                    stopped = true;
                    break;
                }
                try {
                    command = p.next();
                    if (command == null || (p.hasError()
                            && (p.hasLexicalError() || !(solver instanceof org.smtlib.solvers.Solver_test)))) {
                        // A command with a (recovered) syntax error is not sent to a solver. The test solver,
                        // which only type checks, still reports the type error that an empty parenthesized form
                        // always has (so its state is unchanged); an invalid character draws no type error, so
                        // that command is not run at all.
                        IResponse.IError e = p.lastError();
                        run.rejected(command, e != null ? e : config.responseFactory.error("the command could not be parsed"));
                        if (run.stopHere(p, "a parsing error")) {
                            stopped = true;
                            break;
                        }
                        continue;
                    }
                    List<IResponse> validationErrors = TypeChecker.validate(config, command);
                    if (!validationErrors.isEmpty()) {
                        IResponse.IError e = (IResponse.IError) validationErrors.get(0);
                        config.log.logError(e);
                        run.rejected(command, e);
                        command = null;
                        if (run.stopHere(p, "a validation error")) {
                            stopped = true;
                            break;
                        }
                        continue;
                    }
                    if (config.echo) {
                        config.log.logDiag(config.defaultPrinter.toString(command));
                    } else if (config.verbose != 0) {
                        config.log.logDiag("#Command to execute: " + command);
                    }
                    boolean isSmtlibVersionInfo = command instanceof Iset_info si
                            && Content.same(Utils.SMTLIB_VERSION, si.infoflag());
                    if (isSmtlibVersionInfo && !smtlibVersionAllowed) {
                        result = config.responseFactory.error(command.pos(),
                            "The :smt-lib-version attribute may only be set as the first command of a script, or immediately after a reset command");
                    } else {
                        try {
                            solver.setSourceLine(Utils.sourceLine(command));
                            if (pipeliner != null && pipeliner.pipelines(command) && !isSmtlibVersionInfo) {
                                result = pipeliner.sendPipelined(command);
                            } else {
                                // A comment has no response; anything else may depend on earlier ones
                                if (pipeliner != null && !(command instanceof Icomment)) {
                                    if (run.readPipelined(pipeliner, true)) {
                                        stopped = true;
                                        break;
                                    }
                                }
                                executing = true;
                                try {
                                    result = execute(command);
                                } finally {
                                    executing = false;
                                }
                            }
                        } catch (UnsupportedOperationException e) {
                            result = config.responseFactory.error(command.pos(),
                                "The " + info.name() + " solver does not support this operation: " + e.getMessage());
                        }
                        if (!result.isError() && isSmtlibVersionInfo) setSmtlibVersion((Iset_info) command);
                    }
                    // A leading comment does not use up the first-command slot (#42). result is not null here:
                    // no ICommand.execute() returns null.
                    if (!(command instanceof Icomment)) {
                        smtlibVersionAllowed = command instanceof Ireset || (isSmtlibVersionInfo && !result.isError());
                    }
                    if (result instanceof AbstractSolver.Pending pending) {
                        run.hold(command, pending);
                        if (run.readPipelined(pipeliner, false)) {
                            stopped = true;
                            break;
                        }
                        continue;
                    }
                    if (run.executed(command, result) && run.stopHere(p, "a type-checking error")) {
                        stopped = true;
                        break;
                    }
                } catch (IParser.AbortInputException e) {
                    config.topLevel = true;
                    if (run.stopHere(p, "a lexical error")) {
                        stopped = true;
                        break;
                    }
                }
            }
            if (command instanceof Iexit && !config.interactive && !p.atEnd()) stopped = true;
            run.finishPipelined(pipeliner);
        } catch (IOException e) {
            run.fail("IOException reading input: " + e);
        } catch (IParser.ParserException e) {
            run.fail("ParserException reading input: " + e);
        } catch (StackOverflowError e) {
            run.fail("Stack overflow while processing input");
        } catch (OutOfMemoryError e) {
            run.fail("Out of memory while processing input");
        }
        if (run.code == 2) stopped = true;
        run.finishPipelined(pipeliner);
        if (pipeliner != null && pipeliner.outOfStep()) run.code = Math.max(run.code, 1);
        return new RunResult(run.code, List.copyOf(run.executed), List.copyOf(run.errors), stopped, cancelled);
    }

    /** Records a valid :smt-lib-version in the configuration */
    private void setSmtlibVersion(Iset_info si) {
        if (si.value() instanceof IExpr.IDecimal) {
            String v = si.value().toString();
            config.smtlib = SMT.Configuration.SMTLIB.find("V" + v);
            if (config.smtlib == null) {
                SMT.Configuration.SMTLIB[] all = SMT.Configuration.SMTLIB.values();
                config.log.logWarning(si.value().pos(),
                        "SMT-LIB version " + v + " is not one jSMTLIB knows; using " + all[all.length - 1]);
            }
        }
    }

    /** The state of one run */
    private final class Run {
        final /*@Nullable*/ CommandListener listener;
        final boolean stopAtFirstError;
        final boolean explainStop;
        final List<RunResult.Executed> executed = new ArrayList<>();
        final List<IResponse.IError> errors = new ArrayList<>();
        int code = 0;
        /** Set when, stopping at errors, a pipelined command's response is an error: the run stops there */
        boolean pipelineAborted = false;

        Run(/*@Nullable*/ CommandListener listener, boolean stopAtFirstError, boolean explainStop) {
            this.listener = listener;
            this.stopAtFirstError = stopAtFirstError;
            this.explainStop = explainStop;
        }

        void rejected(/*@Nullable*/ ICommand command, IResponse.IError e) {
            code = Math.max(code, 1);
            errors.add(e);
            if (listener != null) listener.rejected(command, e);
        }

        /** Reports a command's response; returns whether it is an error */
        boolean executed(ICommand command, IResponse r) {
            executed.add(new RunResult.Executed(command, r));
            if (listener != null) listener.executed(command, r);
            if (!r.isError()) return false;
            code = Math.max(code, 1);
            errors.add((IResponse.IError) r);
            return true;
        }

        /** After an error: whether the run stops (else, interactively, the rest of the line is skipped) */
        boolean stopHere(CommandSource p, String what) throws IOException {
            if (!stopAtFirstError) return false;
            if (!config.interactive) {
                if (explainStop) config.log.logDiag("Aborting because of " + what);
                return true;
            }
            p.abortLine();
            return false;
        }

        void fail(String message) {
            IResponse.IError e = config.responseFactory.error(message);
            config.log.logError(e);
            errors.add(e);
            code = 2;
        }

        /** Holds the place in the output of a pipelined command's response, which is reported once read */
        void hold(ICommand command, AbstractSolver.Pending pending) {
            config.log.hold(new Log.IPendingOutput() {
                @Override public boolean isReady() { return pending.isReady(); }
                @Override public void print() {
                    if (pipelineAborted) return;
                    if (executed(command, pending.response()) && stopAtFirstError) {
                        if (explainStop) config.log.logDiag("Aborting because of a type-checking error");
                        config.log.discardHeld();
                        pipelineAborted = true;
                    }
                }
            });
        }

        /** Reads the responses to pipelined commands that have arrived (with wait, all of them) and reports what
         *  is ready; returns whether the run is aborted */
        boolean readPipelined(/*@Nullable*/ AbstractSolver pipeliner, boolean wait) {
            if (pipeliner == null) return false;
            pipeliner.readPipelined(wait);
            config.log.flush();
            return pipelineAborted;
        }

        /** At the end of the input, waits for and reports the remaining pipelined responses, unless aborted */
        void finishPipelined(/*@Nullable*/ AbstractSolver pipeliner) {
            if (pipeliner != null && !pipelineAborted) pipeliner.finishPipelined();
            config.log.flush();
            config.log.discardHeld();
        }
    }

    @Override public IResponse reset() { return call(solver::reset); }
    @Override public IResponse reset_assertions() { return call(solver::reset_assertions); }
    @Override public IResponse echo(IStringLiteral arg) { return call(() -> solver.echo(arg)); }
    @Override public void comment(String comment) { if (!(cancelled || closed || exited)) solver.comment(comment); }
    @Override public IResponse set_logic(IPos pos, String logicName) { return call(() -> solver.set_logic(pos, logicName)); }
    @Override public IResponse push(int number) { return call(() -> solver.push(number)); }
    @Override public IResponse pop(int number) { return call(() -> solver.pop(number)); }
    @Override public IResponse assertExpr(IExpr expr) { return call(() -> solver.assertExpr(expr)); }
    @Override public IResponse check_sat() { return call(solver::check_sat); }
    @Override public IResponse check_sat_assuming(IExpr... exprs) { return call(() -> solver.check_sat_assuming(exprs)); }
    @Override public IResponse declare_const(Ideclare_const cmd) { return call(() -> solver.declare_const(cmd)); }
    @Override public IResponse declare_datatype(Ideclare_datatype cmd) { return call(() -> solver.declare_datatype(cmd)); }
    @Override public IResponse declare_datatypes(Ideclare_datatypes cmd) { return call(() -> solver.declare_datatypes(cmd)); }
    @Override public IResponse declare_fun(Ideclare_fun cmd) { return call(() -> solver.declare_fun(cmd)); }
    @Override public IResponse declare_sort(Ideclare_sort cmd) { return call(() -> solver.declare_sort(cmd)); }
    @Override public IResponse declare_sort_parameter(Ideclare_sort_parameter cmd) { return call(() -> solver.declare_sort_parameter(cmd)); }
    @Override public IResponse define_const(Idefine_const cmd) { return call(() -> solver.define_const(cmd)); }
    @Override public IResponse define_fun(Idefine_fun cmd) { return call(() -> solver.define_fun(cmd)); }
    @Override public IResponse define_fun_rec(Idefine_fun_rec cmd) { return call(() -> solver.define_fun_rec(cmd)); }
    @Override public IResponse define_funs_rec(Idefine_funs_rec cmd) { return call(() -> solver.define_funs_rec(cmd)); }
    @Override public IResponse define_sort(Idefine_sort cmd) { return call(() -> solver.define_sort(cmd)); }
    @Override public IResponse set_option(IKeyword option, IAttributeValue value) { return call(() -> solver.set_option(option, value)); }
    @Override public IResponse set_info(IKeyword key, IAttributeValue value) { return call(() -> solver.set_info(key, value)); }
    @Override public IResponse get_assertions() { return call(solver::get_assertions); }
    @Override public IResponse get_proof() { return call(solver::get_proof); }
    @Override public IResponse get_model() { return call(solver::get_model); }
    @Override public IResponse get_unsat_assumptions() { return call(solver::get_unsat_assumptions); }
    @Override public IResponse get_unsat_core() { return call(solver::get_unsat_core); }
    @Override public IResponse get_value(IExpr... terms) { return call(() -> solver.get_value(terms)); }
    @Override public IResponse get_assignment() { return call(solver::get_assignment); }
    @Override public IResponse get_option(IKeyword option) { return call(() -> solver.get_option(option)); }
    @Override public IResponse get_info(IKeyword option) { return call(() -> solver.get_info(option)); }
}
