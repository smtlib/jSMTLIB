/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

/** How {@link SolverHandle#run} runs command text (#260); immutable */
public final class RunOptions {

    /** Told of each command run and its response, and of each error found before a command could run */
    public interface CommandListener {
        /** The command was sent to the solver (or the test solver) and gave the response */
        void executed(ICommand command, IResponse response);

        /** The text could not be parsed, or the command (null if it could not be parsed) failed validation */
        default void rejected(/*@Nullable*/ ICommand command, IResponse.IError error) {}
    }

    private final boolean stopAtFirstError;
    private final boolean validate;
    private final /*@Nullable*/ CommandListener listener;

    private RunOptions(boolean stopAtFirstError, boolean validate, CommandListener listener) {
        this.stopAtFirstError = stopAtFirstError;
        this.validate = validate;
        this.listener = listener;
    }

    /** Validates each command, continues after errors, no listener (decision 14 of #260 is still open) */
    public static RunOptions defaults() {
        return new RunOptions(false, true, null);
    }

    public RunOptions withStopAtFirstError(boolean stop) {
        return new RunOptions(stop, validate, listener);
    }

    /** Whether each command is checked (as the CLI does) before it is sent */
    public RunOptions withValidate(boolean validate) {
        return new RunOptions(stopAtFirstError, validate, listener);
    }

    public RunOptions withListener(/*@Nullable*/ CommandListener listener) {
        return new RunOptions(stopAtFirstError, validate, listener);
    }

    public boolean stopAtFirstError() { return stopAtFirstError; }
    public boolean validate() { return validate; }
    public /*@Nullable*/ CommandListener listener() { return listener; }
}
