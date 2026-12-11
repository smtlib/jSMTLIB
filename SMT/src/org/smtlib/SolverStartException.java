/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

/** Thrown by {@link SmtSession#newSolver} when a solver cannot be started (#260) */
public class SolverStartException extends Exception {
    private static final long serialVersionUID = 1L;

    /** Why a start failed */
    public enum Reason {
        /** No properties entry, no adapter class and no executable has the solver's name */
        UNKNOWN_SOLVER,
        /** The solver is known, but its executable (or launcher) is not found */
        NOT_FOUND,
        /** The executable exists but cannot be executed */
        NOT_EXECUTABLE,
        /** The adapter class the properties name is missing, or cannot be constructed */
        ADAPTER_MISSING,
        /** The solver's jsmtlib.properties entries are not valid (e.g. an unknown capability, an empty command) */
        INVALID_PROPERTIES,
        /** The process did not start, or the solver answered its start with an error */
        FAILED_TO_START,
        /** The start was cancelled, or the session is closed */
        CANCELLED
    }

    private final Reason reason;
    private final transient /*@Nullable*/ SolverInfo info;

    public SolverStartException(Reason reason, String message, /*@Nullable*/ SolverInfo info) {
        super(message);
        this.reason = reason;
        this.info = info;
    }

    public SolverStartException(Reason reason, String message, /*@Nullable*/ SolverInfo info, Throwable cause) {
        super(message, cause);
        this.reason = reason;
        this.info = info;
    }

    public Reason reason() {
        return reason;
    }

    /** What the name was resolved to, as far as it got; null if resolution itself failed */
    public /*@Nullable*/ SolverInfo info() {
        return info;
    }
}
