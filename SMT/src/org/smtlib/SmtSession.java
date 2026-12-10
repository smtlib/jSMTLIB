/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.util.List;

/**
 * A group of solvers with shared settings (#260): it resolves solver names, answers questions about solvers,
 * gives the factories with which terms and commands are built, starts solvers, and cancels or closes them
 * together. Sessions nest: a child inherits its parent's settings and is a group of its own, which the
 * parent's cancelAll and close also reach. A session is thread-safe; the handles it starts are not.
 * <p>
 * Settings are taken when a solver starts: later changes ({@link #update}, {@link #reload}) apply to later
 * starts only. Terms and commands built with a session's factories may be sent to any of its solvers.
 */
public interface SmtSession extends AutoCloseable {

    /** Opens a session; reads the jsmtlib.properties files.
     * @throws IllegalArgumentException if the options' command-line arguments are not valid */
    static SmtSession open(SessionOptions options) {
        return new SessionImpl(null, options);
    }

    /** Opens a session with default settings */
    static SmtSession open() {
        return open(SessionOptions.defaults());
    }

    /** A new child session: these settings over this session's */
    SmtSession child(SessionOptions overrides);

    /** This session's own settings (not those it inherits) */
    SessionOptions options();

    /** Replaces this session's own settings; affects later starts only. Command-line arguments
     *  ({@link SessionOptions#args}) are taken only when a session is opened, and are ignored here. */
    void update(SessionOptions options);

    /** Re-reads the jsmtlib.properties files (for this session and its children) */
    void reload();

    /** The solver folder in effect: the setting, else SMT_SOLVER_DIR; null if neither is given */
    /*@Nullable*/ String solverDir();

    /** The solver a {@code --solver} argument named, or null */
    /*@Nullable*/ String defaultSolver();

    // Language

    IExpr.IFactory exprs();
    ISort.IFactory sorts();
    ICommand.IFactory commands();
    IResponse.IFactory responses();
    IPrinter printer();

    /** A parser over the text, for commands, expressions or sorts; sourceName (or null) names the text in
     *  positions and messages. Parse errors are also logged to the session's listeners. */
    IParser parser(String text, /*@Nullable*/ String sourceName);

    /** Parses the text as a script: all of its commands */
    ICommand.IScript parseScript(String text, /*@Nullable*/ String sourceName) throws IParser.ParserException;

    // Queries

    /** The solvers this session knows: those the properties name, and the versioned executables in the solver
     *  folder; the test solver is not listed */
    List<SolverInfo> solvers();

    /** What the name resolves to, and whether the solver looks usable; never starts anything */
    SolverInfo describe(String solverName);

    // Solvers

    /** Starts the solver; the authoritative check of whether it can be started.
     *  @throws SolverStartException with the reason, if it could not be started */
    SolverHandle start(String solverName) throws SolverStartException;

    /** Starts the solver with these settings over the session's */
    SolverHandle start(String solverName, StartOptions overrides) throws SolverStartException;

    /** The live handles of this session and its children */
    List<SolverHandle> handles();

    /** Cancels every handle of this session and its children, and every start in progress */
    void cancelAll();

    /** Cancels everything, waits (briefly) for the processes to end, and closes this session and its children;
     *  later starts fail with {@link SolverStartException.Reason#CANCELLED} */
    @Override
    void close();

    boolean isClosed();

    /** The number of solver processes of this session and its children that are still alive (for leak checks) */
    int liveProcesses();
}
