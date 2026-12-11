/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.util.List;

/** The result of {@link SolverHandle#run} (#260).
 * @param exitCode 0 if every command parsed, validated and succeeded; 1 otherwise; 2 if the input could not be
 *        read or processing failed outright (as the CLI's exit code)
 * @param executed the commands sent to the solver, each with its response, in order
 * @param errors the errors: parse and validation errors, and error responses, in order
 * @param stopped whether the run stopped before the end of the text (at an error, or at exit)
 * @param cancelled whether the handle was cancelled during the run */
public record RunResult(int exitCode, List<Executed> executed, List<IResponse.IError> errors,
        boolean stopped, boolean cancelled) {

    /** A command and the response it got */
    public record Executed(ICommand command, IResponse response) {}
}
