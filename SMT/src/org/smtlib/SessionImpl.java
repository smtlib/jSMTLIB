/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.io.File;
import java.io.IOException;
import java.util.ArrayList;
import java.util.EnumMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Properties;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Function;

/** The implementation of {@link SmtSession} (#260) over {@link SMT.Configuration}: each start uses a clone of the
 *  session's base configuration, with the session's settings and properties applied. */
final class SessionImpl implements SmtSession {

    /** The suffix of an alias property: {@code org.smtlib.solver_<name>.alias=<other name>} */
    static final String PROPS_ALIAS_SUFFIX = ".alias";

    private static final String[] NAME_SUFFIXES = { Utils.PROPS_EXEC_SUFFIX, Utils.PROPS_ADAPTER_SUFFIX,
            Utils.PROPS_COMMAND_SUFFIX, SolverCapabilities.PROPS_CAPABILITIES_SUFFIX, PROPS_ALIAS_SUFFIX };

    private final /*@Nullable*/ SessionImpl parent;
    private volatile SessionOptions options;
    /** The configuration the session's parsers use and each start clones; logs through {@link #forwarder} */
    private final SMT.Configuration base;
    /** The properties read from the files (the root's; a child uses its parent's) */
    private volatile Properties fileProps;

    private final Set<SessionImpl> children = new LinkedHashSet<>();
    private final Set<SolverHandleImpl> handles = new LinkedHashSet<>();
    private final Set<Starting> starting = new LinkedHashSet<>();
    private boolean closed = false;

    /** A start in progress: the adapter, before its handle exists */
    private static final class Starting {
        final ISolver solver;
        volatile boolean cancelled = false;
        Starting(ISolver solver) { this.solver = solver; }
    }

    SessionImpl(/*@Nullable*/ SessionImpl parent, SessionOptions options) {
        this.parent = parent;
        this.options = options;
        if (parent == null) {
            base = new SMT.Configuration();
            applyArgs(base, options.args()); // also reads the properties files, as the CLI does
            fileProps = base.props;
        } else {
            try {
                base = parent.base.clone();
            } catch (CloneNotSupportedException e) {
                throw new IllegalStateException(e);
            }
            if (!options.args().isEmpty()) applyArgs(base, options.args());
            fileProps = parent.fileProps;
        }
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
                    : "not valid session options: " + args);
        }
    }

    // Settings

    @Override
    public SmtSession child(SessionOptions overrides) {
        synchronized (this) {
            if (closed) throw new IllegalStateException("the session is closed");
            SessionImpl c = new SessionImpl(this, overrides);
            children.add(c);
            return c;
        }
    }

    @Override
    public SessionOptions options() {
        return options;
    }

    @Override
    public void update(SessionOptions options) {
        this.options = options;
    }

    @Override
    public void reload() {
        SessionImpl root = this;
        while (root.parent != null) root = root.parent;
        Properties p = root.base.readProperties();
        root.setFileProps(p);
    }

    private void setFileProps(Properties p) {
        fileProps = p;
        List<SessionImpl> cs;
        synchronized (this) {
            cs = new ArrayList<>(children);
        }
        for (SessionImpl c : cs) c.setFileProps(p);
    }

    /** The first non-null value of the setting, from this session up through its ancestors; else null */
    private <T> /*@Nullable*/ T setting(Function<SessionOptions, T> getter) {
        for (SessionImpl s = this; s != null; s = s.parent) {
            T v = getter.apply(s.options);
            if (v != null) return v;
        }
        return null;
    }

    @Override
    public /*@Nullable*/ String solverDir() {
        String dir = setting(SessionOptions::solverDir);
        return dir != null ? dir : System.getenv("SMT_SOLVER_DIR");
    }

    @Override
    public /*@Nullable*/ String defaultSolver() {
        return base.solvername;
    }

    /** The properties in effect: the files', with each session's own properties laid over them, from the root
     *  down, and then each {@code <key>.<os>-<arch>} entry taking the place of {@code <key>.<os>} */
    Properties properties() {
        Properties p = new Properties();
        p.putAll(fileProps);
        List<SessionImpl> chain = new ArrayList<>();
        for (SessionImpl s = this; s != null; s = s.parent) chain.add(0, s);
        for (SessionImpl s : chain) {
            Properties own = s.options.properties();
            if (own != null) p.putAll(own);
        }
        String platform = SMT.platformName();
        String suffix = "." + platform + "-" + archName();
        for (String key : p.stringPropertyNames()) {
            if (key.endsWith(suffix)) {
                p.setProperty(key.substring(0, key.length() - suffix.length()) + "." + platform, p.getProperty(key));
            }
        }
        return p;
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
                if (c == null || p.commandHasError()) {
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
            for (String suffix : NAME_SUFFIXES) {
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
        for (String n : names) list.add(describe(n, null, props));
        return list;
    }

    @Override
    public SolverInfo describe(String solverName) {
        return describe(solverName, null, properties());
    }

    SolverInfo describe(String name, /*@Nullable*/ String executable, Properties props) {
        Map<SolverCapabilities.Capability, SolverCapabilities.Support> caps =
                new EnumMap<>(SolverCapabilities.Capability.class);
        String canonical = name;
        Set<String> seen = new LinkedHashSet<>();
        String alias;
        while ((alias = props.getProperty(Utils.PROPS_SOLVER_PREFIX + canonical + PROPS_ALIAS_SUFFIX)) != null
                && !alias.isBlank()) {
            if (!seen.add(canonical)) {
                return new SolverInfo(name, canonical, null, null, null, SolverStartException.Reason.UNKNOWN_SOLVER,
                        "the aliases of " + name + " form a cycle: " + seen, Map.copyOf(caps));
            }
            canonical = alias.trim();
        }
        for (SolverCapabilities.Capability c : SolverCapabilities.Capability.values()) {
            caps.put(c, SolverCapabilities.supports(props, canonical, c));
        }
        Map<SolverCapabilities.Capability, SolverCapabilities.Support> capabilities = Map.copyOf(caps);
        SolverResolver.Resolution r;
        try {
            r = SolverResolver.resolve(props, canonical, executable, SMT.platformName(), solverDir(),
                    SolverResolver::forName);
        } catch (ISolver.CreationException e) {
            return new SolverInfo(name, canonical, null, null, null, SolverStartException.Reason.ADAPTER_MISSING,
                    e.getMessage(), capabilities);
        }
        String exec = r.executable();
        List<String> command = r.command() == null ? null : List.of(r.command());
        SolverStartException.Reason problem = null;
        String whyNot = null;
        if (!canonical.equals(Utils.TEST_SOLVER)) {
            boolean known = executable != null || hasEntries(props, canonical)
                    || SolverResolver.forName("org.smtlib.solvers.Solver_"
                            + canonical.replace('-', '_').replace('.', '_')) != null;
            boolean execIsLaunched = command == null || command.get(0).equals(exec);
            if (exec != null && !exists(exec)) {
                problem = known ? SolverStartException.Reason.NOT_FOUND : SolverStartException.Reason.UNKNOWN_SOLVER;
                whyNot = known ? "the executable of " + name + " is not found: " + exec
                        : "no solver is known by the name " + name + " (no executable " + exec + ")";
            } else if (exec != null && execIsLaunched && !executable(exec)) {
                problem = SolverStartException.Reason.NOT_EXECUTABLE;
                whyNot = "the executable of " + name + " cannot be executed: " + exec;
            } else if (command != null && !execIsLaunched && !exists(command.get(0))) {
                problem = SolverStartException.Reason.NOT_FOUND;
                whyNot = "the launcher of " + name + " is not found: " + command.get(0);
            }
        }
        return new SolverInfo(name, canonical, r.adapterClassName(), exec, command, problem, whyNot, capabilities);
    }

    /** Whether the properties have an entry for exactly this solver name */
    private static boolean hasEntries(Properties props, String name) {
        for (String key : props.stringPropertyNames()) {
            if (!key.startsWith(Utils.PROPS_SOLVER_PREFIX)) continue;
            String rest = key.substring(Utils.PROPS_SOLVER_PREFIX.length());
            for (String suffix : NAME_SUFFIXES) {
                if (rest.equals(name + suffix) || rest.startsWith(name + suffix + ".")) return true;
            }
        }
        return false;
    }

    /** The file a resolved executable names: the path, else (for a simple name) the file found on the PATH;
     *  on Windows also with .exe; null if there is none */
    private static /*@Nullable*/ File file(String exec) {
        File f = new File(exec);
        if (isFile(f) != null) return isFile(f);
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
    public SolverHandle start(String solverName) throws SolverStartException {
        return start(solverName, StartOptions.defaults());
    }

    @Override
    public SolverHandle start(String solverName, StartOptions overrides) throws SolverStartException {
        if (isClosed()) throw new SolverStartException(SolverStartException.Reason.CANCELLED, "the session is closed", null);
        Properties props = properties();
        SolverInfo info = describe(solverName, overrides.executable(), props);
        if (info.problem() != null) throw new SolverStartException(info.problem(), info.whyNot(), info);

        SMT.Configuration config;
        try {
            config = base.clone();
        } catch (CloneNotSupportedException e) {
            throw new IllegalStateException(e);
        }
        config.props = props;
        config.solvername = info.canonicalName();
        config.executable = info.executable();
        Double timeout = overrides.timeout() != null ? overrides.timeout() : setting(SessionOptions::timeout);
        if (timeout != null) config.timeout = timeout;
        Double total = overrides.timeoutTotal() != null ? overrides.timeoutTotal() : setting(SessionOptions::timeoutTotal);
        if (total != null) config.timeoutTotal = total;
        Integer seed = overrides.seed() != null ? overrides.seed() : setting(SessionOptions::seed);
        if (seed != null) config.seed = seed;
        if (overrides.logfile() != null) config.logfile = overrides.logfile();
        if (overrides.listener() != null) config.log.addListener(overrides.listener());

        ISolver solver;
        try {
            solver = config.createSolver(info.canonicalName(), info.executable());
        } catch (ISolver.CreationException e) {
            throw new SolverStartException(SolverStartException.Reason.ADAPTER_MISSING, e.getMessage(), info, e);
        }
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
        } finally {
            synchronized (this) {
                starting.remove(s);
            }
        }
        if (s.cancelled) {
            SolverHandleImpl.endTree(solver);
            throw new SolverStartException(SolverStartException.Reason.CANCELLED, "the start of " + solverName + " was cancelled", info);
        }
        if (r.isError()) {
            SolverHandleImpl.endTree(solver);
            throw new SolverStartException(SolverStartException.Reason.FAILED_TO_START,
                    solverName + " failed to start: " + ((IResponse.IError) r).errorMsg(), info);
        }
        SolverHandleImpl h = new SolverHandleImpl(this, solver, config, info);
        synchronized (this) {
            if (!closed) {
                handles.add(h);
                return h;
            }
        }
        h.cancel();
        throw new SolverStartException(SolverStartException.Reason.CANCELLED, "the session was closed during the start", info);
    }

    /** Called by a handle that has ended */
    synchronized void ended(SolverHandleImpl h) {
        handles.remove(h);
    }

    @Override
    public List<SolverHandle> handles() {
        List<SolverHandle> list = new ArrayList<>();
        List<SessionImpl> cs;
        synchronized (this) {
            list.addAll(handles);
            cs = new ArrayList<>(children);
        }
        for (SessionImpl c : cs) list.addAll(c.handles());
        return list;
    }

    @Override
    public void cancelAll() {
        List<SolverHandleImpl> hs;
        List<Starting> ss;
        List<SessionImpl> cs;
        synchronized (this) {
            hs = new ArrayList<>(handles);
            ss = new ArrayList<>(starting);
            cs = new ArrayList<>(children);
        }
        for (Starting s : ss) {
            s.cancelled = true;
            SolverHandleImpl.endTree(s.solver);
        }
        for (SolverHandleImpl h : hs) h.cancel();
        for (SessionImpl c : cs) c.cancelAll();
    }

    @Override
    public void close() {
        List<SolverHandleImpl> hs;
        List<SessionImpl> cs;
        synchronized (this) {
            if (closed) return;
            closed = true;
            hs = new ArrayList<>(handles);
            cs = new ArrayList<>(children);
        }
        cancelAll();
        for (SessionImpl c : cs) c.close();
        for (SolverHandleImpl h : hs) h.waitForEnd(2000);
        if (parent != null) {
            synchronized (parent) {
                parent.children.remove(this);
            }
        }
    }

    @Override
    public synchronized boolean isClosed() {
        return closed;
    }

    @Override
    public int liveProcesses() {
        int n = 0;
        List<SessionImpl> cs;
        synchronized (this) {
            for (SolverHandleImpl h : handles) if (h.processAlive()) n++;
            for (Starting s : starting) if (SolverHandleImpl.processAlive(s.solver)) n++;
            cs = new ArrayList<>(children);
        }
        for (SessionImpl c : cs) n += c.liveProcesses();
        return n;
    }

    // Logging

    /** The listeners of this session's settings, then its ancestors' */
    private final Log.IListener forwarder = new Log.IListener() {
        private void each(java.util.function.Consumer<Log.IListener> action) {
            for (SessionImpl s = SessionImpl.this; s != null; s = s.parent) {
                Log.IListener l = s.options.listener();
                if (l != null) action.accept(l);
            }
        }
        @Override public void logOut(String msg) { each(l -> l.logOut(msg)); }
        @Override public void logOutNoln(String msg) { each(l -> l.logOutNoln(msg)); }
        @Override public void logOut(IResponse result) { each(l -> l.logOut(result)); }
        @Override public void logError(String msg) { each(l -> l.logError(msg)); }
        @Override public void logError(IResponse.IError result) { each(l -> l.logError(result)); }
        @Override public void logDiag(String msg) { each(l -> l.logDiag(msg)); }
        @Override public void logWarning(IPos pos, String msg) { each(l -> l.logWarning(pos, msg)); }
        @Override public void indent(String chars) { each(l -> l.indent(chars)); }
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
