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

    /** Ends the adapter's process and every process it started (#257): the descendants are found before the
     *  process ends, since they are re-parented once it has */
    static void endTree(ISolver solver) {
        Process p = process(solver);
        List<ProcessHandle> descendants = p == null ? List.of() : p.toHandle().descendants().toList();
        try {
            solver.forceExit();
        } catch (RuntimeException e) {
            // ending anyway
        }
        if (p != null) p.destroyForcibly();
        for (ProcessHandle d : descendants) d.destroyForcibly();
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
        if (cancelled || closed) return;
        cancelled = true;
        endTree(solver);
        session.ended(this);
    }

    @Override
    public void close() {
        if (cancelled || closed) return;
        closed = true;
        if (!exited && isAliveIgnoringFlags()) {
            try {
                solver.exit();
            } catch (RuntimeException e) {
                // ended below
            }
        }
        waitForEnd(1000);
        endTree(solver);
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

    // Commands

    @Override
    public IResponse execute(ICommand command) {
        IResponse r = call(() -> solver.execute(command));
        if (command instanceof Iexit && !cancelled) ended();
        return r;
    }

    @Override
    public IResponse execute(ICommand.IScript script) {
        IResponse r = call(() -> script.execute(solver));
        List<ICommand> commands = script.commands();
        if (!cancelled && commands != null && commands.stream().anyMatch(c -> c instanceof Iexit)) ended();
        return r;
    }

    /** After an exit command */
    private void ended() {
        exited = true;
        waitForEnd(1000);
        endTree(solver);
        session.ended(this);
    }

    @Override
    public RunResult run(String text, /*@Nullable*/ String sourceName, RunOptions options) {
        List<RunResult.Executed> executed = new ArrayList<>();
        List<IResponse.IError> errors = new ArrayList<>();
        RunOptions.CommandListener listener = options.listener();
        IParser p = SessionImpl.parser(config, text, sourceName);
        boolean stopped = false;
        try {
            while (!p.isEOD()) {
                if (cancelled || closed || exited) {
                    stopped = true;
                    break;
                }
                ICommand c = p.parseCommand();
                if (c == null || p.commandHasError()) {
                    IResponse.IError e = p.lastError();
                    if (e == null) e = config.responseFactory.error("the command could not be parsed");
                    errors.add(e);
                    if (listener != null) listener.rejected(c, e);
                    if (options.stopAtFirstError()) {
                        stopped = !p.isEOD();
                        break;
                    }
                    continue;
                }
                if (options.validate()) {
                    List<IResponse> invalid = TypeChecker.validate(config, c);
                    if (!invalid.isEmpty()) {
                        IResponse.IError e = (IResponse.IError) invalid.get(0);
                        errors.add(e);
                        if (listener != null) listener.rejected(c, e);
                        if (options.stopAtFirstError()) {
                            stopped = true;
                            break;
                        }
                        continue;
                    }
                }
                IResponse r = execute(c);
                executed.add(new RunResult.Executed(c, r));
                if (listener != null) listener.executed(c, r);
                if (r.isError()) {
                    errors.add((IResponse.IError) r);
                    if (options.stopAtFirstError()) {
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
