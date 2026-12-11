/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

/** The outcome of a check-sat, as a {@link SolverHandle} reports it (#260) */
public enum CheckSatOutcome {
    SAT, UNSAT,
    /** unknown, including a query's timeout (ask :reason-unknown for the reason) */
    UNKNOWN,
    /** the solver's total time limit was reached (the timeout response) */
    TIMEOUT,
    /** the handle was cancelled */
    CANCELLED,
    /** an error response, or any other response */
    ERROR;

    /** The outcome a check-sat response stands for; responses are compared with those of the given factory */
    public static CheckSatOutcome of(IResponse response, IResponse.IFactory factory) {
        if (factory.sat().equals(response)) return SAT;
        if (factory.unsat().equals(response)) return UNSAT;
        if (factory.unknown().equals(response)) return UNKNOWN;
        if (factory.timeout().equals(response)) return TIMEOUT;
        return ERROR;
    }
}
