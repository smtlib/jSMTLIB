/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.util.List;
import java.util.Map;

/** What a session resolves a solver name to (#260).
 * @param name the name asked for
 * @param canonicalName the name after aliases; its jsmtlib.properties entries apply
 * @param adapterClass the adapter class name, or null if it could not be determined
 * @param executable the resolved executable, or null if there is none (the test solver)
 * @param command the launch command, or null if the executable is run directly
 * @param problem why the solver cannot be started, or null if it can (as far as can be told without starting it)
 * @param whyNot a message explaining the problem, or null
 * @param capabilities what the properties record about the solver's support for each capability */
public record SolverInfo(String name, String canonicalName, /*@Nullable*/ String adapterClass,
        /*@Nullable*/ String executable, /*@Nullable*/ List<String> command,
        /*@Nullable*/ SolverStartException.Reason problem, /*@Nullable*/ String whyNot,
        Map<SolverCapabilities.Capability, SolverCapabilities.Support> capabilities) {

    /** Whether nothing is known to prevent starting the solver */
    public boolean usable() {
        return problem == null;
    }
}
