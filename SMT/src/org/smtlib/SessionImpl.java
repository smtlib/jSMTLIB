/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.io.File;
import java.io.IOException;
import java.lang.reflect.InvocationTargetException;
import java.util.ArrayList;
import java.util.EnumMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Properties;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.CopyOnWriteArrayList;

/** The implementation of {@link SmtSession} (#260) over {@link SMT.Configuration}: each start uses a clone of the
 *  session's base configuration, with the session's properties. */
final class SessionImpl implements SmtSession {

    /** The configuration the session's parsers use and each start clones; logs to {@link #listeners} */
    private final SMT.Configuration base;
    /** The properties read from the files: those of {@link #fileProperties}, when the session opened or reloaded */
    private volatile Properties fileProps;

    /** The properties files' contents, read once per process (#259); replaced by a reload */
    private static /*@Nullable*/ Properties sharedFileProps = null;

    /** The properties files' contents, read now if they have not been or if reread is set; not to be modified */
    private static synchronized Properties fileProperties(boolean reread) {
        if (sharedFileProps == null || reread) sharedFileProps = new SMT.Configuration().readProperties();
        return sharedFileProps;
    }
    private volatile /*@Nullable*/ Properties overlay = null;
    private volatile /*@Nullable*/ String solverDir = null;
    private final List<Log.IListener> listeners = new CopyOnWriteArrayList<>();
    /** The --adapter argument: the default solver's adapter class; null if not given */
    private final /*@Nullable*/ String defaultAdapter;
    /** Whether --solver or --logics was given: if not, the properties in effect at each start decide */
    private final boolean solverGiven;
    private final boolean logicsGiven;

    private final Set<SolverHandleImpl> handles = new LinkedHashSet<>();
    private final Set<Starting> starting = new LinkedHashSet<>();
    private boolean closed = false;

    /** A start in progress: the adapter, before its handle exists */
    private static final class Starting {
        final ISolver solver;
        volatile boolean cancelled = false;
        Starting(ISolver solver) { this.solver = solver; }
    }

    SessionImpl(List<String> args) {
        base = new SMT.Configuration();
        boolean solver = false;
        boolean logics = false;
        for (String a : args) {
            solver |= a.equals("--solver") || a.equals("-s");
            logics |= a.equals("--logics") || a.equals("-L");
        }
        fileProps = fileProperties(false);
        base.props = new Properties();
        base.props.putAll(fileProps); // so that the CLI does not read the files again
        applyArgs(base, args);
        defaultAdapter = base.adapter;
        base.adapter = null; // given to the default solver only, not to every start
        solverGiven = solver;
        logicsGiven = logics;
        base.log.clearListeners();
        base.log.addListener(forwarder);
    }

    /** Reads command-line arguments into the configuration, as the CLI does, with nothing printed
     * @throws IllegalArgumentException with the first error, if they are not valid */
    private static void applyArgs(SMT.Configuration config, List<String> args) {
        SMT smt = new SMT();
        smt.smtConfig = config;
        ErrorCapture capture = new ErrorCapture();
        java.io.PrintStream out = config.log.getOut();
        java.io.PrintStream diag = config.log.getDiag();
        java.io.PrintStream none = new java.io.PrintStream(java.io.OutputStream.nullOutputStream());
        List<Log.IListener> saved = new ArrayList<>(config.log.listeners);
        config.log.clearListeners();
        config.log.addListener(capture);
        config.log.setChannels(none, none);
        int r;
        try {
            r = smt.processCommandLine(args.toArray(String[]::new), config);
        } finally {
            // --out and --diag may have set channels of their own
            config.log.setChannels(config.log.getOut() == none ? out : config.log.getOut(),
                    config.log.getDiag() == none ? diag : config.log.getDiag());
            config.log.clearListeners();
            for (Log.IListener l : saved) config.log.addListener(l);
        }
        if (r != 0) {
            throw new IllegalArgumentException(capture.first != null ? capture.first
                    : "not valid session arguments: " + args);
        }
    }

    // Settings

    @Override
    public void setSolverDir(/*@Nullable*/ String dir) {
        solverDir = dir;
    }

    @Override
    public /*@Nullable*/ String solverDir() {
        String dir = solverDir;
        return dir != null ? dir : System.getenv("SMT_SOLVER_DIR");
    }

    @Override
    public void setProperties(/*@Nullable*/ Properties props) {
        Properties copy = null;
        if (props != null) {
            copy = new Properties();
            copy.putAll(props);
        }
        overlay = copy;
    }

    @Override
    public void reload() {
        fileProps = fileProperties(true);
    }

    @Override
    public String defaultSolver() {
        if (solverGiven) return base.solvername;
        String p = properties().getProperty(Utils.PROPS_DEFAULT_SOLVER);
        return p == null || p.isBlank() ? Utils.TEST_SOLVER : p.trim();
    }

    @Override
    public void addListener(Log.IListener listener) {
        listeners.add(listener);
    }

    @Override
    public void removeListener(Log.IListener listener) {
        listeners.remove(listener);
    }

    /** The properties in effect: the files', with the session's own laid over them */
    Properties properties() {
        Properties p = new Properties();
        p.putAll(fileProps);
        Properties own = overlay;
        if (own != null) p.putAll(own);
        return p;
    }

    private SolverNames names(Properties props) {
        return new SolverNames(props, SMT.platformName(), archName(), SolverResolver::forName);
    }

    /** The processor architecture as platform-qualified property keys name it: arm64, x64, or the JVM's name */
    static String archName() {
        String arch = System.getProperty("os.arch", "").toLowerCase();
        if (arch.equals("aarch64") || arch.equals("arm64")) return "arm64";
        if (arch.equals("amd64") || arch.equals("x86_64")) return "x64";
        return arch;
    }

    // Language

    @Override public IExpr.IFactory exprs() { return base.exprFactory; }
    @Override public ISort.IFactory sorts() { return base.sortFactory; }
    @Override public ICommand.IFactory commands() { return base.commandFactory; }
    @Override public IResponse.IFactory responses() { return base.responseFactory; }
    @Override public IPrinter printer() { return base.defaultPrinter; }

    @Override
    public IParser parser(String text, /*@Nullable*/ String sourceName) {
        return parser(base, text, sourceName);
    }

    static IParser parser(SMT.Configuration config, String text, /*@Nullable*/ String sourceName) {
        return config.smtFactory.createParser(config, config.smtFactory.createSource(text, sourceName));
    }

    @Override
    public ICommand.IScript parseScript(String text, /*@Nullable*/ String sourceName) throws IParser.ParserException {
        IParser p = parser(text, sourceName);
        List<ICommand> list = new ArrayList<>();
        try {
            while (!p.isEOD()) {
                ICommand c = p.parseCommand();
                if (c == null || c instanceof ICommand.Ierror || p.commandHasError()) {
                    IResponse.IError e = p.lastError();
                    throw new IParser.ParserException(e == null ? null : e.pos(),
                            e == null ? "the text is not a valid script" : e.errorMsg());
                }
                list.add(c);
            }
        } catch (IOException e) {
            throw new IParser.ParserException(null, e.getMessage());
        }
        return new org.smtlib.impl.Script(null, list);
    }

    // Queries

    @Override
    public List<SolverInfo> solvers() {
        Properties props = properties();
        Set<String> names = new TreeSet<>();
        for (String key : props.stringPropertyNames()) {
            if (!key.startsWith(Utils.PROPS_SOLVER_PREFIX)) continue;
            String rest = key.substring(Utils.PROPS_SOLVER_PREFIX.length());
            for (String suffix : SolverNames.SUFFIXES) {
                int k = rest.lastIndexOf(suffix);
                if (k > 0 && (rest.length() == k + suffix.length() || rest.charAt(k + suffix.length()) == '.')) {
                    names.add(rest.substring(0, k));
                    break;
                }
            }
        }
        String dir = solverDir();
        File[] files = dir == null ? null : new File(dir).listFiles();
        if (files != null) {
            for (File f : files) {
                String n = f.getName();
                if (n.toLowerCase().endsWith(".exe")) n = n.substring(0, n.length() - 4);
                if (f.isFile() && f.canExecute() && n.matches("[A-Za-z][A-Za-z0-9]*(-[A-Za-z]+)?-[0-9][0-9.]*")) names.add(n);
            }
        }
        names.remove(Utils.TEST_SOLVER);
        List<SolverInfo> list = new ArrayList<>();
        for (String n : names) list.add(describe(n, null, null, props));
        return list;
    }

    @Override
    public SolverInfo describe(String solverName) {
        return describe(solverName, null, null, properties());
    }

    SolverInfo describe(String name, /*@Nullable*/ String executable, /*@Nullable*/ String adapter, Properties props) {
        SolverNames.Resolution r;
        try {
            r = names(props).resolve(name, executable, adapter);
        } catch (ISolver.CreationException e) {
            Map<SolverCapabilities.Capability, SolverCapabilities.Support> caps;
            try {
                caps = names(props).capabilities(name);
            } catch (IllegalArgumentException x) {
                caps = unknownCapabilities();
            }
            return new SolverInfo(name, null, null, null, SolverStartException.Reason.ADAPTER_MISSING,
                    e.getMessage(), caps);
        } catch (IllegalArgumentException e) {
            return new SolverInfo(name, null, null, null, SolverStartException.Reason.INVALID_PROPERTIES,
                    e.getMessage(), unknownCapabilities());
        }
        String dir = solverDir();
        String exec = r.executable() == null ? null : SMT.resolveExecutablePath(r.executable(), dir);
        List<String> command = null;
        if (r.command() != null) {
            List<String> c = new ArrayList<>(r.command());
            if (exec != null) {
                if (c.contains("%exec%")) c.replaceAll(w -> w.equals("%exec%") ? exec : w);
                else c.set(0, exec);
            }
            command = List.copyOf(c);
        }
        SolverStartException.Reason problem = null;
        String whyNot = null;
        if (!name.equals(Utils.TEST_SOLVER)) {
            boolean execIsLaunched = command == null || command.get(0).equals(exec);
            if (!r.known()) {
                problem = SolverStartException.Reason.UNKNOWN_SOLVER;
                whyNot = "no solver is known by the name " + name;
            } else if (exec != null && !exists(exec)) {
                problem = SolverStartException.Reason.NOT_FOUND;
                whyNot = "the executable of " + name + " is not found: " + exec;
            } else if (exec != null && execIsLaunched && !executable(exec)) {
                problem = SolverStartException.Reason.NOT_EXECUTABLE;
                whyNot = "the executable of " + name + " cannot be executed: " + exec;
            } else if (command != null && !execIsLaunched && !exists(command.get(0))) {
                problem = SolverStartException.Reason.NOT_FOUND;
                whyNot = "the launcher of " + name + " is not found: " + command.get(0);
            }
        }
        return new SolverInfo(name, r.adapterClassName(), exec, command, problem, whyNot, r.capabilities());
    }

    private static Map<SolverCapabilities.Capability, SolverCapabilities.Support> unknownCapabilities() {
        Map<SolverCapabilities.Capability, SolverCapabilities.Support> m =
                new EnumMap<>(SolverCapabilities.Capability.class);
        for (SolverCapabilities.Capability c : SolverCapabilities.Capability.values()) {
            m.put(c, SolverCapabilities.Support.UNKNOWN);
        }
        return Map.copyOf(m);
    }

    /** The file a resolved executable names: the path, else (for a simple name) the file found on the PATH;
     *  on Windows also with .exe; null if there is none */
    private static /*@Nullable*/ File file(String exec) {
        File f = isFile(new File(exec));
        if (f != null) return f;
        if (exec.indexOf('/') >= 0 || exec.indexOf(File.separatorChar) >= 0) return null;
        String path = System.getenv("PATH");
        if (path == null) return null;
        for (String d : path.split(File.pathSeparator)) {
            if (d.isEmpty()) continue;
            File g = isFile(new File(d, exec));
            if (g != null) return g;
        }
        return null;
    }

    private static /*@Nullable*/ File isFile(File f) {
        if (f.isFile()) return f;
        if (SMT.platformName().equals("windows")) {
            File g = new File(f.getPath() + ".exe");
            if (g.isFile()) return g;
        }
        return null;
    }

    private static boolean exists(String exec) {
        return file(exec) != null;
    }

    private static boolean executable(String exec) {
        File f = file(exec);
        return f != null && f.canExecute();
    }

    // Solvers

    @Override
    public SolverHandle newSolver(/*@Nullable*/ String solverName, String... args) throws SolverStartException {
        return newSolver(solverName, null, args);
    }

    @Override
    public SolverHandle newSolver(/*@Nullable*/ String solverName, /*@Nullable*/ Log.IListener listener,
            String... args) throws SolverStartException {
        List<String> given = List.of(args);
        if (given.contains("--solver") || given.contains("-s")) {
            throw new IllegalArgumentException("The solver is named by newSolver's first argument, not by --solver");
        }
        boolean execOrAdapter = given.contains("--exec") || given.contains("-e") || given.contains("--adapter");
        String name = solverName == null ? defaultSolver() : solverName;
        if (solverName == null && name.equals(Utils.TEST_SOLVER) && (execOrAdapter || base.executable != null)) {
            throw new SolverStartException(SolverStartException.Reason.UNKNOWN_SOLVER,
                    "an executable or adapter was given but no solver name (the default solver is test)", null);
        }
        if (isClosed()) throw new SolverStartException(SolverStartException.Reason.CANCELLED, "the session is closed", null);
        SMT.Configuration config;
        try {
            config = base.clone();
        } catch (CloneNotSupportedException e) {
            Utils.jacocoNeverExecuted(); // Configuration is Cloneable
            throw new IllegalStateException(e);
        }
        if (listener != null) {
            config.log.clearListeners();
            config.log.addListener(listener);
        }
        // the session's --exec and --adapter belong to the default solver only
        config.solvername = name;
        if (solverName != null) config.executable = null;
        config.adapter = solverName == null ? defaultAdapter : null;
        applyArgs(config, given);
        String adapter = config.adapter;
        config.adapter = null;
        boolean logics = logicsGiven || given.contains("--logics") || given.contains("-L");
        return startNamed(name, config, config.executable, adapter, logics);
    }

    private SolverHandle startNamed(String name, SMT.Configuration config, /*@Nullable*/ String executable,
            /*@Nullable*/ String adapter, boolean logicsGiven) throws SolverStartException {
        Properties props = properties();
        SolverInfo info = describe(name, executable, adapter, props);
        if (info.problem() != null) throw new SolverStartException(info.problem(), info.whyNot(), info);

        config.props = props;
        config.solvername = name;
        config.executable = info.executable();
        if (!logicsGiven) {
            String lp = props.getProperty(Utils.PROPS_LOGIC_PATH);
            config.logicPath = lp == null || lp.isBlank() ? null : lp.trim();
        }

        ISolver solver = construct(config, info);
        Starting s = new Starting(solver);
        synchronized (this) {
            if (closed) throw new SolverStartException(SolverStartException.Reason.CANCELLED, "the session is closed", info);
            starting.add(s);
        }
        IResponse r;
        try {
            r = solver.start();
        } catch (RuntimeException e) {
            r = config.responseFactory.error(String.valueOf(e.getMessage()));
        }
        SolverHandleImpl h = new SolverHandleImpl(this, solver, config, info);
        // Leaving 'starting' and joining 'handles' happen together, under the lock cancelAll takes, so a
        // cancelAll either marks this start cancelled first or finds the handle after
        boolean cancelled;
        synchronized (this) {
            starting.remove(s);
            cancelled = s.cancelled || closed;
            if (!cancelled && !r.isError()) {
                handles.add(h);
                return h;
            }
        }
        SolverHandleImpl.endTree(solver);
        if (cancelled) {
            throw new SolverStartException(SolverStartException.Reason.CANCELLED, "the start of " + name + " was cancelled", info);
        }
        throw new SolverStartException(SolverStartException.Reason.FAILED_TO_START,
                name + " failed to start: " + ((IResponse.IError) r).errorMsg(), info);
    }

    /** Constructs the adapter, as {@link SMT.Configuration#createSolver} does, with what the session resolved */
    private static ISolver construct(SMT.Configuration config, SolverInfo info) throws SolverStartException {
        Class<?> adapter = SolverResolver.forName(info.adapterClass());
        if (adapter == null) {
            throw new SolverStartException(SolverStartException.Reason.ADAPTER_MISSING,
                    "Could not find the adapter class " + info.adapterClass(), info);
        }
        try {
            if (info.command() == null) {
                return (ISolver) adapter.getConstructor(SMT.Configuration.class, String.class)
                        .newInstance(config, info.executable());
            }
            return (ISolver) adapter.getConstructor(SMT.Configuration.class, String[].class)
                    .newInstance(config, info.command().toArray(String[]::new));
        } catch (NoSuchMethodException | IllegalAccessException | InstantiationException e) {
            throw new SolverStartException(SolverStartException.Reason.ADAPTER_MISSING,
                    "Could not construct the adapter " + info.adapterClass() + ": " + e, info, e);
        } catch (InvocationTargetException e) {
            throw new SolverStartException(SolverStartException.Reason.ADAPTER_MISSING,
                    "The constructor of " + info.adapterClass() + " failed: " + e.getCause(), info, e);
        }
    }

    /** Called by a handle that has ended */
    synchronized void ended(SolverHandleImpl h) {
        handles.remove(h);
    }

    @Override
    public synchronized List<SolverHandle> handles() {
        return new ArrayList<>(handles);
    }

    @Override
    public void cancelAll() {
        List<SolverHandleImpl> hs;
        List<Starting> ss;
        synchronized (this) {
            hs = new ArrayList<>(handles);
            ss = new ArrayList<>(starting);
            for (Starting s : ss) s.cancelled = true;
        }
        for (Starting s : ss) SolverHandleImpl.endTree(s.solver);
        for (SolverHandleImpl h : hs) h.cancel();
    }

    @Override
    public void close() {
        List<SolverHandleImpl> hs;
        synchronized (this) {
            if (closed) return;
            closed = true;
            hs = new ArrayList<>(handles);
        }
        cancelAll();
        for (SolverHandleImpl h : hs) h.waitForEnd(2000);
    }

    @Override
    public synchronized boolean isClosed() {
        return closed;
    }

    @Override
    public synchronized int liveProcesses() {
        int n = 0;
        for (SolverHandleImpl h : handles) if (h.processAlive()) n++;
        for (Starting s : starting) if (SolverHandleImpl.processAlive(s.solver)) n++;
        return n;
    }

    // Logging

    /** Passes what the session's configurations log to the session's listeners */
    private final Log.IListener forwarder = new Log.IListener() {
        @Override public void logOut(String msg) { for (Log.IListener l : listeners) l.logOut(msg); }
        @Override public void logOutNoln(String msg) { for (Log.IListener l : listeners) l.logOutNoln(msg); }
        @Override public void logOut(IResponse result) { for (Log.IListener l : listeners) l.logOut(result); }
        @Override public void logError(String msg) { for (Log.IListener l : listeners) l.logError(msg); }
        @Override public void logError(IResponse.IError result) { for (Log.IListener l : listeners) l.logError(result); }
        @Override public void logDiag(String msg) { for (Log.IListener l : listeners) l.logDiag(msg); }
        @Override public void logWarning(IPos pos, String msg) { for (Log.IListener l : listeners) l.logWarning(pos, msg); }
        @Override public void indent(String chars) { for (Log.IListener l : listeners) l.indent(chars); }
    };

    /** Keeps the first error message logged (while command-line arguments are read) */
    private static final class ErrorCapture implements Log.IListener {
        /*@Nullable*/ String first = null;
        @Override public void logOut(String msg) {}
        @Override public void logOutNoln(String msg) {}
        @Override public void logOut(IResponse result) {}
        @Override public void logError(String msg) { if (first == null) first = msg; }
        @Override public void logError(IResponse.IError result) { if (first == null) first = result.errorMsg(); }
        @Override public void logDiag(String msg) {}
        @Override public void indent(String chars) {}
    }
}
