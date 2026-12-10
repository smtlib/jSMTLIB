/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Properties;

/** Settings for an {@link SmtSession} (#260); immutable. A setting left null is inherited: from the parent
 *  session for a child, else from jSMTLIB's defaults (and, for the solver folder, SMT_SOLVER_DIR). */
public final class SessionOptions {
    private final List<String> args;
    private final /*@Nullable*/ String solverDir;
    private final /*@Nullable*/ Properties properties;
    private final /*@Nullable*/ Double timeout;
    private final /*@Nullable*/ Double timeoutTotal;
    private final /*@Nullable*/ Integer seed;
    private final /*@Nullable*/ Log.IListener listener;

    private SessionOptions(List<String> args, String solverDir, Properties properties, Double timeout,
            Double timeoutTotal, Integer seed, Log.IListener listener) {
        this.args = args;
        this.solverDir = solverDir;
        this.properties = properties;
        this.timeout = timeout;
        this.timeoutTotal = timeoutTotal;
        this.seed = seed;
        this.listener = listener;
    }

    /** No settings: everything inherited */
    public static SessionOptions defaults() {
        return new SessionOptions(List.of(), null, null, null, null, null, null);
    }

    /** Settings given as jsmtlib command-line options (e.g. {@code --smtlib}, {@code --timeout}, {@code --set-option});
     *  checked when a session is opened with them. Options that name inputs or a solver are recorded but
     *  start nothing; {@link SmtSession#defaultSolver} gives the {@code --solver} value. */
    public static SessionOptions fromArgs(String... args) {
        return defaults().withArgs(args);
    }

    public SessionOptions withArgs(String... args) {
        List<String> a = new ArrayList<>(this.args);
        Collections.addAll(a, args);
        return new SessionOptions(List.copyOf(a), solverDir, properties, timeout, timeoutTotal, seed, listener);
    }

    /** The folder in which solver executables named without a directory are looked for (then the PATH) */
    public SessionOptions withSolverDir(/*@Nullable*/ String dir) {
        return new SessionOptions(args, dir, properties, timeout, timeoutTotal, seed, listener);
    }

    /** Properties laid over those read from the jsmtlib.properties files */
    public SessionOptions withProperties(/*@Nullable*/ Properties props) {
        Properties copy = null;
        if (props != null) {
            copy = new Properties();
            copy.putAll(props);
        }
        return new SessionOptions(args, solverDir, copy, timeout, timeoutTotal, seed, listener);
    }

    /** The time limit, in seconds, for each check-sat; 0 or less for none */
    public SessionOptions withTimeout(/*@Nullable*/ Double seconds) {
        return new SessionOptions(args, solverDir, properties, seconds, timeoutTotal, seed, listener);
    }

    /** The time limit, in seconds, for a solver's whole run; 0 or less for none */
    public SessionOptions withTimeoutTotal(/*@Nullable*/ Double seconds) {
        return new SessionOptions(args, solverDir, properties, timeout, seconds, seed, listener);
    }

    /** The random seed each solver is given (0: the solver's default) */
    public SessionOptions withSeed(/*@Nullable*/ Integer seed) {
        return new SessionOptions(args, solverDir, properties, timeout, timeoutTotal, seed, listener);
    }

    /** A listener for what the session's solvers log (errors, diagnostics, output) */
    public SessionOptions withListener(/*@Nullable*/ Log.IListener listener) {
        return new SessionOptions(args, solverDir, properties, timeout, timeoutTotal, seed, listener);
    }

    public List<String> args() { return args; }
    public /*@Nullable*/ String solverDir() { return solverDir; }
    /** A copy of the properties laid over the files' properties, or null */
    public /*@Nullable*/ Properties properties() {
        if (properties == null) return null;
        Properties copy = new Properties();
        copy.putAll(properties);
        return copy;
    }
    public /*@Nullable*/ Double timeout() { return timeout; }
    public /*@Nullable*/ Double timeoutTotal() { return timeoutTotal; }
    public /*@Nullable*/ Integer seed() { return seed; }
    public /*@Nullable*/ Log.IListener listener() { return listener; }
}
