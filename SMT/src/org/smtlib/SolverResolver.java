/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.util.Properties;
import java.util.function.Function;

/** For internal use only (public so that the tests can reach it); not part of the API.
 *  Resolves a solver name, from the merged jsmtlib.properties, to the adapter class and the
 *  executable or command that {@link SMT.Configuration#createSolver} constructs it with (#123).
 *  The platform, solver directory and class lookup are passed in, so that the rules can be
 *  tested with no solver installed. */
public final class SolverResolver {

    private SolverResolver() {}

    /** The result of {@link #resolve}: the adapter class (and its name, for messages), and the
     *  executable, or the command array if the properties give one */
    public record Resolution(String solvername, Class<?> adapterClass, String adapterClassName,
            /*@Nullable*/ String executable, /*@Nullable*/ String[] command) {}

    /** {@link Class#forName(String)}, or null if there is no such class: the production class lookup */
    public static /*@Nullable*/ Class<?> forName(String name) {
        try {
            return Class.forName(name);
        } catch (ClassNotFoundException e) {
            return null;
        }
    }

    /** Resolves the solver by the rules of {@link SmtSession} (#259): the adapter, command and capabilities
     *  come from the most specific level of the name that gives them (for the adapter, its {@code .adapter}
     *  property, then a {@code Solver_<level>} class; else {@code Solver_smt}); the executable is the one
     *  given, else the name's own {@code .exec}, else (unless a command with no {@code %exec%} is the whole
     *  launch) the name itself, resolved by {@link SMT#resolveExecutablePath} and put in the command in place
     *  of {@code %exec%}, or as its first element if there is no {@code %exec%}. Every property may have an
     *  {@code .<platform>-<arch>} or {@code .<platform>} variant. Unlike a session, this does not ask whether
     *  the name is known. The {@code test} pseudo-solver is {@code Solver_test}, with the executable as given.
     * @param props the merged properties, or null for none
     * @param solvername the name of the solver
     * @param executable the caller's executable, or null to resolve one
     * @param platform the platform name, as {@code SMT.platformName()} gives it
     * @param solverDir the solver directory (SMT_SOLVER_DIR), or null
     * @param classLookup the class with a given name, or null if there is none
     * @throws ISolver.CreationException if a configured adapter class is not found, or a {@code .command} or
     *         {@code .capabilities} property is not valid */
    public static Resolution resolve(/*@Nullable*/ Properties props, String solvername, /*@Nullable*/ String executable,
            String platform, /*@Nullable*/ String solverDir, Function<String, Class<?>> classLookup)
            throws ISolver.CreationException {
        return resolve(props, solvername, executable, null, platform, solverDir, classLookup);
    }

    /** As {@link #resolve(Properties, String, String, String, String, Function)}, with the adapter class given
     *  (--adapter; a name without a package is in org.smtlib.solvers), or null to resolve it */
    public static Resolution resolve(/*@Nullable*/ Properties props, String solvername, /*@Nullable*/ String executable,
            /*@Nullable*/ String adapter, String platform, /*@Nullable*/ String solverDir,
            Function<String, Class<?>> classLookup) throws ISolver.CreationException {
        if (solvername.equals(Utils.TEST_SOLVER)) {
            return new Resolution(solvername, org.smtlib.solvers.Solver_test.class,
                    org.smtlib.solvers.Solver_test.class.getName(), executable, null);
        }
        SolverNames names = new SolverNames(props == null ? new Properties() : props, platform,
                SessionImpl.archName(), classLookup);
        SolverNames.Resolution r;
        try {
            r = names.resolve(solvername, executable, adapter);
        } catch (IllegalArgumentException e) {
            throw new ISolver.CreationException(e.getMessage());
        }
        String exec = r.executable() == null ? null : SMT.resolveExecutablePath(r.executable(), solverDir);
        String[] command = r.command() == null ? null : r.command().toArray(String[]::new);
        if (command != null && exec != null) {
            boolean substituted = false;
            for (int i = 0; i < command.length; i++) {
                if (command[i].equals("%exec%")) {
                    command[i] = exec;
                    substituted = true;
                }
            }
            if (!substituted) command[0] = exec;
        }
        return new Resolution(solvername, r.adapterClass(), r.adapterClassName(), exec, command);
    }

    /** The executable the properties configure for the solver: {@code .exec.<platform>-<arch>}, then
     *  {@code .exec.<platform>}, then {@code .exec}; null if none is given, or it is blank. A platform-specific override is
     *  for solvers whose executable filename itself differs by platform (e.g. z3-4.3 ships as
     *  z3-4.3.1 on Unix/macOS but z3-4.3.2 on Windows). Not resolved to a path. */
    public static /*@Nullable*/ String configuredExecutable(/*@Nullable*/ Properties props, String solvername, String platform) {
        if (props == null) return null;
        return new SolverNames(props, platform, SessionImpl.archName(), SolverResolver::forName)
                .get(solvername, Utils.PROPS_EXEC_SUFFIX);
    }
}
