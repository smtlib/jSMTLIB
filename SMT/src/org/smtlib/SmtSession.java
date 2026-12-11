/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.util.List;
import java.util.Properties;

/**
 * A group of solvers with shared settings (#260): it resolves solver names, answers questions about solvers,
 * gives the factories with which terms and commands are built, starts solvers, and cancels or closes them
 * together. A session is thread-safe; the handles it starts are not.
 * <p>
 * Settings are taken when a solver starts: later changes apply to later starts only. Terms and commands built
 * with a session's factories may be sent to any of its solvers, and the factories may be used from any thread.
 * <p>
 * Solver names (#259): a name such as {@code z3-4.3.1} has the levels {@code z3-4.3.1}, {@code z3-4.3},
 * {@code z3-4} and {@code z3} (its family). The adapter, command and capabilities come from the most specific
 * level that gives them (for the adapter, its {@code .adapter} property, then a {@code Solver_<level>} class);
 * the executable is the name's own {@code .exec}, else the name itself. Every property may have an
 * {@code .<os>-<arch>} or {@code .<os>} variant, looked up in that order before the plain key.
 */
public interface SmtSession extends AutoCloseable {

    /** Opens a session; the jsmtlib.properties files are read when the first session opens. The arguments are jsmtlib command-line options
     *  (e.g. {@code --solver}, {@code --exec}, {@code --timeout}, {@code --seed}, {@code --smtlib}), and
     *  {@code --adapter <class>}, the default solver's adapter (which needs {@code --solver}); options that
     *  name inputs are recorded but run nothing.
     * @throws IllegalArgumentException if the arguments are not valid */
    static SmtSession open(String... args) {
        return new SessionImpl(List.of(args));
    }

    // Settings

    /** Sets the folder in which executables named without a directory are looked for (then the PATH);
     *  null for SMT_SOLVER_DIR */
    void setSolverDir(/*@Nullable*/ String dir);

    /** The solver folder in effect: the one set, else SMT_SOLVER_DIR; null if neither is given */
    /*@Nullable*/ String solverDir();

    /** Sets properties to lay over those read from the jsmtlib.properties files (a copy is kept); null for none */
    void setProperties(/*@Nullable*/ Properties props);

    /** Re-reads the jsmtlib.properties files, which are otherwise read once per process; sessions opened later
     *  also get the new contents, other open sessions keep what they had */
    void reload();

    /** The default solver name: the {@code --solver} argument, else the {@code org.smtlib.default-solver}
     *  property, else {@code test} */
    String defaultSolver();

    /** Adds a listener for what the session and its solvers log (errors, diagnostics, output) */
    void addListener(Log.IListener listener);

    void removeListener(Log.IListener listener);

    // Language

    IExpr.IFactory exprs();
    ISort.IFactory sorts();
    ICommand.IFactory commands();
    IResponse.IFactory responses();

    /** The printer; its {@code toString} may be used from any thread */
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

    /** Creates and starts a new solver, returning its handle; the authoritative check of whether it can be
     *  started. A null name is the default solver, with the session's {@code --exec} and {@code --adapter}
     *  arguments, if they were given.
     *  <p>The arguments are command-line arguments for this solver only, over the session's: its launch
     *  settings, such as {@code --exec <path>} (relative to the current directory; a simple name is looked for
     *  in the solver folder, then on the PATH), {@code --adapter <class>} (a name with no package is in
     *  {@code org.smtlib.solvers}; with it a solver that jsmtlib.properties does not know can be run),
     *  {@code --timeout}, {@code --timeout-total}, {@code --seed} and {@code --set-option}. The solver is named by
     *  the first parameter, not by {@code --solver}.
     *  @throws IllegalArgumentException if an argument is not valid
     *  @throws SolverStartException with the reason, if it could not be started; UNKNOWN_SOLVER if the name is
     *          null, {@code --exec} or {@code --adapter} is given, and the default solver is {@code test};
     *          ADAPTER_MISSING if the adapter is not found */
    SolverHandle newSolver(/*@Nullable*/ String solverName, String... args) throws SolverStartException;

    /** As {@link #newSolver(String, String...)}, with the solver's log output (from its start on) going to the
     *  listener instead of the session's listeners; with a null listener, to the session's listeners */
    SolverHandle newSolver(/*@Nullable*/ String solverName, /*@Nullable*/ Log.IListener listener, String... args)
            throws SolverStartException;

    /** The live handles */
    List<SolverHandle> handles();

    /** Cancels every handle, and every start in progress */
    void cancelAll();

    /** Cancels everything, waits (briefly) for the processes to end, and closes the session; later starts
     *  fail with {@link SolverStartException.Reason#CANCELLED} */
    @Override
    void close();

    boolean isClosed();

    /** The number of this session's solver processes that are still alive (for leak checks) */
    int liveProcesses();
}
