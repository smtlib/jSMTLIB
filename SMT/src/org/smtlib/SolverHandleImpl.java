/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import java.util.function.Function;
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
    /** With --typecheck and a real solver, the test solver that checks each command first */
    private final /*@Nullable*/ TypecheckShadow shadow;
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
        this.shadow = TypecheckShadow.forSolver(config, solver);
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
        Process p = process(solver);
        List<ProcessHandle> descendants = descendants(solver);
        try {
            solver.forceExit();
        } catch (RuntimeException e) {
            // ending anyway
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
        if (!exited && isAliveIgnoringFlags()) {
            try {
                solver.exit();
            } catch (RuntimeException e) {
                // ended below
            }
        }
        endAfterExit(p);
    }

    /** After an exit (or a close's exit): waits briefly for the process, then ends it and its descendants */
    private void endAfterExit(/*@Nullable*/ Process p) {
        if (p != null) {
            try {
                p.waitFor(1000, java.util.concurrent.TimeUnit.MILLISECONDS);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
            }
            p.destroyForcibly();
        }
        endTree(solver, doomed);
        finish();
    }

    private void finish() {
        finished = true;
        session.ended(this);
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

    /** Runs an operation on the adapter, as call does, unless the --typecheck shadow rejects it first */
    private IResponse gated(Function<ISolver,IResponse> op) {
        return call(() -> {
            IResponse.IError refused = shadow == null ? null : shadow.gate(op);
            return refused != null ? refused : op.apply(solver);
        });
    }

    // Commands

    @Override
    public IResponse execute(ICommand command) {
        if (!(command instanceof Iexit)) return call(() -> {
            IResponse.IError refused = shadow == null ? null : shadow.check(command);
            return refused != null ? refused : solver.execute(command);
        });
        doomed = descendants(solver);
        Process p = process(solver);
        IResponse r = call(() -> solver.execute(command));
        if (!cancelled && !finished) {
            exited = true;
            endAfterExit(p);
        }
        return r;
    }

    @Override
    public IResponse execute(ICommand.IScript script) {
        List<ICommand> commands = script.commands();
        if (commands == null || commands.stream().noneMatch(c -> c instanceof Iexit)) {
            return call(() -> script.execute(shadow == null ? solver : shadow.gating(solver)));
        }
        doomed = descendants(solver);
        Process p = process(solver);
        IResponse r = call(() -> script.execute(shadow == null ? solver : shadow.gating(solver)));
        // The script stops at its first error, which may come before its exit
        boolean exitRan = solver instanceof AbstractSolver a && p != null ? a.solverProcess == null : !r.isError();
        if (exitRan && !cancelled && !finished) {
            exited = true;
            endAfterExit(p);
        } else {
            doomed = List.of();
        }
        return r;
    }

    @Override
    public RunResult run(String text, /*@Nullable*/ String sourceName, boolean stopAtFirstError,
            /*@Nullable*/ CommandListener listener) {
        List<RunResult.Executed> executed = new ArrayList<>();
        List<IResponse.IError> errors = new ArrayList<>();
        IParser p = SessionImpl.parser(config, text, sourceName);
        boolean stopped = false;
        try {
            while (!p.isEOD()) {
                if (cancelled || closed || exited) {
                    stopped = true;
                    break;
                }
                ICommand c = p.parseCommand();
                if (c == null || c instanceof ICommand.Ierror || p.commandHasError()) {
                    IResponse.IError e = p.lastError();
                    if (e == null) e = config.responseFactory.error("the command could not be parsed");
                    errors.add(e);
                    if (listener != null) listener.rejected(c, e);
                    if (stopAtFirstError) {
                        stopped = !p.isEOD();
                        break;
                    }
                    continue;
                }
                List<IResponse> invalid = config.validates(solver) ? TypeChecker.validate(config, c) : List.of();
                if (!invalid.isEmpty()) {
                    IResponse.IError e = (IResponse.IError) invalid.get(0);
                    errors.add(e);
                    if (listener != null) listener.rejected(c, e);
                    if (stopAtFirstError) {
                        stopped = true;
                        break;
                    }
                    continue;
                }
                solver.setSourceLine(Utils.sourceLine(c));
                IResponse r = execute(c);
                executed.add(new RunResult.Executed(c, r));
                if (listener != null) listener.executed(c, r);
                if (r.isError()) {
                    errors.add((IResponse.IError) r);
                    if (stopAtFirstError) {
                        stopped = true;
                        break;
                    }
                }
                if (c instanceof Iexit) {
                    stopped = !p.isEOD();
                    break;
                }
            }
        } catch (IOException | IParser.ParserException e) {
            IResponse.IError err = config.responseFactory.error(String.valueOf(e.getMessage()));
            errors.add(err);
            if (listener != null) listener.rejected(null, err);
            stopped = true;
        }
        return new RunResult(errors.isEmpty() ? 0 : 1, List.copyOf(executed), List.copyOf(errors), stopped, cancelled);
    }

    @Override public IResponse reset() { return gated(ISolver::reset); }
    @Override public IResponse reset_assertions() { return gated(ISolver::reset_assertions); }
    @Override public IResponse echo(IStringLiteral arg) { return call(() -> solver.echo(arg)); }
    @Override public void comment(String comment) { if (!(cancelled || closed || exited)) solver.comment(comment); }
    @Override public IResponse set_logic(IPos pos, String logicName) { return gated(s -> s.set_logic(pos, logicName)); }
    @Override public IResponse push(int number) { return gated(s -> s.push(number)); }
    @Override public IResponse pop(int number) { return gated(s -> s.pop(number)); }
    @Override public IResponse assertExpr(IExpr expr) { return gated(s -> s.assertExpr(expr)); }
    @Override public IResponse check_sat() { return call(solver::check_sat); }
    @Override public IResponse check_sat_assuming(IExpr... exprs) { return call(() -> {
        IResponse.IError refused = shadow == null ? null : shadow.literals(List.of(exprs));
        return refused != null ? refused : solver.check_sat_assuming(exprs);
    }); }
    @Override public IResponse declare_const(Ideclare_const cmd) { return gated(s -> s.declare_const(cmd)); }
    @Override public IResponse declare_datatype(Ideclare_datatype cmd) { return gated(s -> s.declare_datatype(cmd)); }
    @Override public IResponse declare_datatypes(Ideclare_datatypes cmd) { return gated(s -> s.declare_datatypes(cmd)); }
    @Override public IResponse declare_fun(Ideclare_fun cmd) { return gated(s -> s.declare_fun(cmd)); }
    @Override public IResponse declare_sort(Ideclare_sort cmd) { return gated(s -> s.declare_sort(cmd)); }
    @Override public IResponse declare_sort_parameter(Ideclare_sort_parameter cmd) { return gated(s -> s.declare_sort_parameter(cmd)); }
    @Override public IResponse define_const(Idefine_const cmd) { return gated(s -> s.define_const(cmd)); }
    @Override public IResponse define_fun(Idefine_fun cmd) { return gated(s -> s.define_fun(cmd)); }
    @Override public IResponse define_fun_rec(Idefine_fun_rec cmd) { return gated(s -> s.define_fun_rec(cmd)); }
    @Override public IResponse define_funs_rec(Idefine_funs_rec cmd) { return gated(s -> s.define_funs_rec(cmd)); }
    @Override public IResponse define_sort(Idefine_sort cmd) { return gated(s -> s.define_sort(cmd)); }
    @Override public IResponse set_option(IKeyword option, IAttributeValue value) { return call(() -> {
        if (shadow != null && Utils.GLOBAL_DECLARATIONS.equals(option.value())) shadow.follow(s -> s.set_option(option, value));
        return solver.set_option(option, value);
    }); }
    @Override public IResponse set_info(IKeyword key, IAttributeValue value) { return call(() -> solver.set_info(key, value)); }
    @Override public IResponse get_assertions() { return call(solver::get_assertions); }
    @Override public IResponse get_proof() { return call(solver::get_proof); }
    @Override public IResponse get_model() { return call(solver::get_model); }
    @Override public IResponse get_unsat_assumptions() { return call(solver::get_unsat_assumptions); }
    @Override public IResponse get_unsat_core() { return call(solver::get_unsat_core); }
    @Override public IResponse get_value(IExpr... terms) { return call(() -> {
        IResponse.IError refused = shadow == null ? null : shadow.terms(List.of(terms));
        return refused != null ? refused : solver.get_value(terms);
    }); }
    @Override public IResponse get_assignment() { return call(solver::get_assignment); }
    @Override public IResponse get_option(IKeyword option) { return call(() -> solver.get_option(option)); }
    @Override public IResponse get_info(IKeyword option) { return call(() -> solver.get_info(option)); }
}
