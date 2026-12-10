/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

/** Settings for one {@link SmtSession#start}, overriding the session's (#260); immutable. A setting left null
 *  is the session's. */
public final class StartOptions {
    private final /*@Nullable*/ String executable;
    private final /*@Nullable*/ Double timeout;
    private final /*@Nullable*/ Double timeoutTotal;
    private final /*@Nullable*/ Integer seed;
    private final /*@Nullable*/ String logfile;
    private final /*@Nullable*/ Log.IListener listener;

    private StartOptions(String executable, Double timeout, Double timeoutTotal, Integer seed, String logfile,
            Log.IListener listener) {
        this.executable = executable;
        this.timeout = timeout;
        this.timeoutTotal = timeoutTotal;
        this.seed = seed;
        this.logfile = logfile;
        this.listener = listener;
    }

    public static StartOptions defaults() {
        return new StartOptions(null, null, null, null, null, null);
    }

    /** The executable to run instead of the one the solver name resolves to; a relative path is relative to
     *  the current directory, a simple name is looked for in the solver folder, then on the PATH */
    public StartOptions withExecutable(/*@Nullable*/ String exec) {
        return new StartOptions(exec, timeout, timeoutTotal, seed, logfile, listener);
    }

    public StartOptions withTimeout(/*@Nullable*/ Double seconds) {
        return new StartOptions(executable, seconds, timeoutTotal, seed, logfile, listener);
    }

    public StartOptions withTimeoutTotal(/*@Nullable*/ Double seconds) {
        return new StartOptions(executable, timeout, seconds, seed, logfile, listener);
    }

    public StartOptions withSeed(/*@Nullable*/ Integer seed) {
        return new StartOptions(executable, timeout, timeoutTotal, seed, logfile, listener);
    }

    /** A file to which the commands sent to the solver are written */
    public StartOptions withLogfile(/*@Nullable*/ String file) {
        return new StartOptions(executable, timeout, timeoutTotal, seed, file, listener);
    }

    /** A listener for what this solver logs, in addition to the session's */
    public StartOptions withListener(/*@Nullable*/ Log.IListener listener) {
        return new StartOptions(executable, timeout, timeoutTotal, seed, logfile, listener);
    }

    public /*@Nullable*/ String executable() { return executable; }
    public /*@Nullable*/ Double timeout() { return timeout; }
    public /*@Nullable*/ Double timeoutTotal() { return timeoutTotal; }
    public /*@Nullable*/ Integer seed() { return seed; }
    public /*@Nullable*/ String logfile() { return logfile; }
    public /*@Nullable*/ Log.IListener listener() { return listener; }
}
