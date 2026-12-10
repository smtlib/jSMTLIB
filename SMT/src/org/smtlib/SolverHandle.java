/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

/**
 * One solver process and the conversation with it (#260). A handle exists only for a solver that started.
 * It is used by one thread at a time, except that any thread may call {@link #cancel}, {@link #state} and
 * {@link #isAlive}. After a cancel or close, commands answer with an error response.
 */
public interface SolverHandle extends ISolverCommands, AutoCloseable {

    /** The state of a handle */
    enum State {
        /** waiting for a command */
        READY,
        /** a command is running */
        BUSY,
        /** closed, or ended by an exit command */
        EXITED,
        /** cancelled */
        CANCELLED,
        /** the process ended on its own */
        FAILED
    }

    /** What the solver's name resolved to */
    SolverInfo info();

    /** The session that started this solver */
    SmtSession session();

    State state();

    boolean isAlive();

    /** Executes one command */
    IResponse execute(ICommand command);

    /** Executes the script's commands, stopping at the first error (as {@link ICommand.IScript#execute}) */
    IResponse execute(ICommand.IScript script);

    /** Told of each command run and its response, and of each error found before a command could run */
    interface CommandListener {
        /** The command was sent to the solver (or the test solver) and gave the response */
        void executed(ICommand command, IResponse response);
        /** The text could not be parsed, or the command (null if it could not be parsed) failed validation */
        default void rejected(/*@Nullable*/ ICommand command, IResponse.IError error) {}
    }

    /** Parses and runs command text, as the command line does: each command is parsed, validated, sent, and
     *  reported to the listener (if not null). The run continues after errors unless stopAtFirstError is set
     *  (for follow-up queries), and stops at an exit command and at cancel. */
    RunResult run(String text, /*@Nullable*/ String sourceName, boolean stopAtFirstError,
            /*@Nullable*/ CommandListener listener);

    /** The outcome of the last check-sat, while the assertions it concerns are unchanged; else null */
    /*@Nullable*/ CheckSatOutcome lastCheckSat();

    /** The outcome a check-sat response stands for, CANCELLED if this handle was cancelled */
    CheckSatOutcome outcomeOf(IResponse response);

    /** Ends the solver at once (its process and any processes it started); safe from any thread and at any time.
     *  A command running in another thread returns an error response. */
    void cancel();

    /** Ends the solver: an exit command, then the process (tree) is ended if it is still running; idempotent */
    @Override
    void close();
}
