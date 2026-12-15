package org.smtlib.test;

import java.io.File;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;
import java.util.Properties;
import java.util.Map;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicReference;

import org.junit.After;
import org.junit.Assert;
import org.junit.Assume;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;
import org.junit.rules.Timeout;
import org.smtlib.CheckSatOutcome;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IParser;
import org.smtlib.IResponse;
import org.smtlib.Log;
import org.smtlib.RunResult;
import org.smtlib.SmtSession;
import org.smtlib.SolverHandle;
import org.smtlib.SolverCapabilities.Capability;
import org.smtlib.SolverCapabilities.Support;
import org.smtlib.SolverInfo;
import org.smtlib.SolverStartException;
import org.smtlib.SolverStartException.Reason;

/** The session API (#260): SmtSession, SolverHandle and their supporting types */
public class SessionApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);
    @Rule public TemporaryFolder tmp = new TemporaryFolder();

    private static final String PREFIX = "org.smtlib.solver_";
    private static final boolean WINDOWS = System.getProperty("os.name", "").toLowerCase().contains("win");
    private static final String SCRIPT = "(set-logic QF_LIA)(declare-fun x () Int)(assert (> x 0))(check-sat)";

    private SmtSession session;

    @Before
    public void open() {
        session = SmtSession.open();
    }

    @After
    public void close() {
        session.close();
        Assert.assertEquals("solver processes left running", 0, session.liveProcesses());
    }

    private static Properties props(String... keyValues) {
        Properties p = new Properties();
        for (int i = 0; i < keyValues.length; i += 2) p.setProperty(keyValues[i], keyValues[i + 1]);
        return p;
    }

    /** An executable shell script in the temporary folder */
    private File script(String name, String body) throws Exception {
        File f = tmp.newFile(name);
        Files.writeString(f.toPath(), "#!/bin/sh\n" + body + "\n");
        Assert.assertTrue(f.setExecutable(true));
        return f;
    }

    /** The platform part of platform-qualified property keys, as jSMTLIB computes it */
    private static String platform() {
        String os = System.getProperty("os.name", "").toLowerCase();
        return os.contains("win") ? "windows" : os.contains("mac") ? "macos" : "linux";
    }

    private static String arch() {
        String a = System.getProperty("os.arch", "").toLowerCase();
        return a.equals("aarch64") || a.equals("arm64") ? "arm64" : a.equals("amd64") || a.equals("x86_64") ? "x64" : a;
    }

    private static String z3() {
        String dir = System.getenv("SMT_SOLVER_DIR");
        return dir != null && (new File(dir, "z3-4.16.0").isFile() || new File(dir, "z3-4.16.0.exe").isFile())
                ? "z3-4.16.0" : null;
    }

    // Starting and running

    @Test
    public void testSolverRunsAScript() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            Assert.assertEquals(SolverHandle.State.READY, h.state());
            RunResult r = h.run(SCRIPT, "t.smt2", false, null);
            Assert.assertEquals(r.errors().toString(), 0, r.exitCode());
            Assert.assertEquals(4, r.executed().size());
            Assert.assertEquals(CheckSatOutcome.UNKNOWN, h.lastCheckSat());
            Assert.assertEquals(1, session.handles().size());
            h.close();
            Assert.assertEquals(SolverHandle.State.EXITED, h.state());
            Assert.assertTrue(session.handles().isEmpty());
        }
    }

    @Test
    public void runReportsEachCommandAndStopsAtFirstErrorWhenAsked() throws Exception {
        // (assert y) gets an error response; the last command does not parse
        String text = "(set-logic QF_LIA)(assert y)(declare-fun x () Int)(check-sat)(assert";
        List<String> seen = new ArrayList<>();
        SolverHandle.CommandListener l = new SolverHandle.CommandListener() {
            @Override public void executed(ICommand c, IResponse r) { seen.add(r.isError() ? "error" : "ok"); }
            @Override public void rejected(ICommand c, IResponse.IError e) { seen.add("rejected"); }
        };
        try (SolverHandle h = session.newSolver("test")) {
            RunResult r = h.run(text, null, false, l);
            Assert.assertEquals(1, r.exitCode());
            Assert.assertEquals(2, r.errors().size());
            Assert.assertFalse(r.stopped());
            Assert.assertEquals(List.of("ok", "error", "ok", "ok", "rejected"), seen);
        }
        seen.clear();
        try (SolverHandle h = session.newSolver("test")) {
            RunResult r = h.run(text, null, true, l);
            Assert.assertTrue(r.stopped());
            Assert.assertEquals(List.of("ok", "error"), seen);
        }
    }

    @Test
    public void handleTakesCommandsBuiltWithTheSessionFactories() throws Exception {
        IExpr.IFactory f = session.exprs();
        try (SolverHandle h = session.newSolver("test")) {
            Assert.assertFalse(h.set_logic(null, "QF_LIA").isError());
            Assert.assertFalse(h.push(1).isError());
            Assert.assertFalse(h.assertExpr(session.parser("(= 1 1)", null).parseExpr()).isError());
            Assert.assertFalse(h.assertExpr(f.symbol("true")).isError());
            Assert.assertEquals(CheckSatOutcome.UNKNOWN, h.outcomeOf(h.check_sat()));
            Assert.assertFalse(h.pop(1).isError());
        }
    }

    @Test
    public void exitCommandEndsTheHandle() throws Exception {
        SolverHandle h = session.newSolver("test");
        h.run("(exit)(set-logic QF_LIA)", null, false, null);
        Assert.assertEquals(SolverHandle.State.EXITED, h.state());
        Assert.assertTrue(h.push(1).isError());
        Assert.assertTrue(session.handles().isEmpty());
    }

    // :smt-lib-version and settings (#207); define-const is new in 2.7

    private static void assertNeeds27(RunResult r) {
        Assert.assertEquals(r.errors().toString(), 1, r.errors().size());
        Assert.assertTrue(r.errors().get(0).errorMsg(), r.errors().get(0).errorMsg().contains("requires SMT-LIB V2.7"));
    }

    @Test
    public void setInfoVersionAppliesToLaterCommands() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            RunResult r = h.run("(set-info :smt-lib-version 2.6)(set-logic QF_LIA)(define-const c Int 0)", null, false, null);
            assertNeeds27(r);
        }
        try (SolverHandle h = session.newSolver("test")) {
            IExpr.IFactory f = session.exprs();
            Assert.assertFalse(h.set_info(f.keyword(":smt-lib-version"), f.decimal("2.6")).isError());
            RunResult r = h.run("(set-logic QF_LIA)(define-const c Int 0)", null, false, null);
            assertNeeds27(r);
        }
    }

    @Test
    public void resetForgetsTheVersion() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            RunResult r = h.run("(set-info :smt-lib-version 2.6)(reset)(set-logic QF_LIA)(define-const c Int 0)", null, false, null);
            Assert.assertEquals(r.errors().toString(), 0, r.exitCode());
        }
        try (SolverHandle h = session.newSolver("test")) {
            h.run("(set-info :smt-lib-version 2.6)", null, false, null);
            Assert.assertFalse(h.reset().isError());
            RunResult r = h.run("(set-logic QF_LIA)(define-const c Int 0)", null, false, null);
            Assert.assertEquals(r.errors().toString(), 0, r.exitCode());
        }
    }

    @Test
    public void handlesDoNotShareScriptSettings() throws Exception {
        IExpr.IFactory f = session.exprs();
        try (SolverHandle h1 = session.newSolver("test")) {
            RunResult r1 = h1.run("(set-info :smt-lib-version 2.6)(set-option :print-success false)", null, false, null);
            Assert.assertEquals(r1.errors().toString(), 0, r1.exitCode());
            try (SolverHandle h2 = session.newSolver("test")) {
                Assert.assertEquals("true", session.printer().toString(h2.get_option(f.keyword(":print-success"))));
                RunResult r2 = h2.run("(set-logic QF_LIA)(define-const c Int 0)", null, false, null);
                Assert.assertEquals(r2.errors().toString(), 0, r2.exitCode());
            }
        }
    }

    // Parsing

    @Test
    public void parserReadsCommandsAndExpressions() throws Exception {
        IParser p = session.parser("(set-option :produce-models true)", null);
        Assert.assertTrue(p.parseCommand() instanceof ICommand.Iset_option);
        Assert.assertTrue(p.isEOD());
        Assert.assertNotNull(session.parser("(+ x 1)", null).parseExpr());
        Assert.assertEquals(4, session.parseScript(SCRIPT, null).commands().size());
    }

    @Test(expected = IParser.ParserException.class)
    public void parseScriptRejectsBadText() throws Exception {
        session.parseScript("(set-logic QF_LIA)(assert", null);
    }

    @Test
    public void sessionListenerGetsParseErrors() throws Exception {
        List<String> errors = new ArrayList<>();
        try (SmtSession s = SmtSession.open()) {
            s.addListener(new Collect(errors));
            s.parser("(assert", null).parseCommand();
            Assert.assertFalse(errors.isEmpty());
        }
    }

    // Resolution and describe

    @Test
    public void unknownSolverIsReportedByDescribeAndStart() {
        SolverInfo i = session.describe("no-such-solver-1.0");
        Assert.assertEquals(Reason.UNKNOWN_SOLVER, i.problem());
        Assert.assertFalse(i.usable());
        try {
            session.newSolver("no-such-solver-1.0");
            Assert.fail("started");
        } catch (SolverStartException e) {
            Assert.assertEquals(Reason.UNKNOWN_SOLVER, e.reason());
            Assert.assertEquals(i, e.info());
        }
    }

    @Test
    public void knownSolverWithMissingExecutableIsNotFound() throws Exception {
        try (SmtSession s = SmtSession.open()) {
            s.setProperties(props(PREFIX + "ghost.exec", tmp.getRoot() + "/ghost-1.0"));
            Assert.assertEquals(Reason.NOT_FOUND, s.describe("ghost").problem());
        }
    }

    @Test
    public void missingAdapterClassIsReported() throws Exception {
        try (SmtSession s = SmtSession.open()) {
            s.setProperties(props(PREFIX + "odd.adapter", "no.such.Adapter"));
            Assert.assertEquals(Reason.ADAPTER_MISSING, s.describe("odd").problem());
            try {
                s.newSolver("odd");
                Assert.fail("started");
            } catch (SolverStartException e) {
                Assert.assertEquals(Reason.ADAPTER_MISSING, e.reason());
            }
        }
    }

    @Test
    public void architectureKeyOverridesPlatformKey() throws Exception {
        String root = tmp.getRoot().getPath();
        try (SmtSession s = SmtSession.open()) {
            s.setProperties(props(
                PREFIX + "multi.exec", root + "/plain",
                PREFIX + "multi.exec." + platform(), root + "/os",
                PREFIX + "multi.exec." + platform() + "-" + arch(), root + "/arch"));
            Assert.assertEquals(root + "/arch", s.describe("multi").executable());
        }
    }

    /** #259 rules: adapter, command and capabilities from the most specific level; the executable is not
     *  inherited; a family or series picks its default version by .exec */
    @Test
    public void namesResolveThroughTheirLevels() throws Exception {
        String cvc5 = "org.smtlib.solvers.Solver_cvc5";
        String recent = "org.smtlib.solvers.Solver_z3_recent";
        try (SmtSession s = SmtSession.open()) {
            s.setSolverDir(tmp.getRoot().getPath());
            s.setProperties(props(
                    PREFIX + "fam.adapter", cvc5,
                    PREFIX + "fam.exec", "fam-1.0",
                    PREFIX + "fam.capabilities", "strings,proofs",
                    PREFIX + "fam-1.adapter", recent,
                    PREFIX + "fam-1.exec", "fam-1.4",
                    PREFIX + "fam-1.command", "java,-jar,%exec%",
                    PREFIX + "fam-1.capabilities", "-strings,datatypes"));
            SolverInfo i = s.describe("fam-1.2.3");
            Assert.assertEquals(recent, i.adapterClass());
            Assert.assertTrue(i.executable(), i.executable().endsWith("/fam-1.2.3"));
            Assert.assertEquals(List.of("java", "-jar", i.executable()), i.command());
            Assert.assertEquals(Reason.NOT_FOUND, i.problem());
            Assert.assertEquals(Map.of(Capability.STRINGS, Support.NO, Capability.DATATYPES, Support.YES,
                    Capability.PROOFS, Support.YES, Capability.FLOATING_POINT, Support.UNKNOWN), i.capabilities());
            i = s.describe("fam-2.0");
            Assert.assertEquals(cvc5, i.adapterClass());
            Assert.assertNull(i.command());
            Assert.assertEquals(Support.YES, i.capabilities().get(Capability.STRINGS));
            Assert.assertTrue(s.describe("fam").executable().endsWith("/fam-1.0"));
            Assert.assertTrue(s.describe("fam-1").executable().endsWith("/fam-1.4"));
            // a class at an intermediate level comes before a property at a less specific one
            Assert.assertEquals("org.smtlib.solvers.Solver_yices2_2_6", s.describe("yices2-2.6.9").adapterClass());
            // a name with no entries and no class at any level is unknown
            Assert.assertEquals(Reason.UNKNOWN_SOLVER, s.describe("famx-1.0").problem());
            Assert.assertEquals(Reason.NOT_FOUND, s.describe("fam-9").problem());
        }
    }

    @Test
    public void platformKeyOverridesPlainKeyForEveryProperty() throws Exception {
        try (SmtSession s = SmtSession.open()) {
            s.setProperties(props(
                    PREFIX + "plat.adapter", "org.smtlib.solvers.Solver_cvc5",
                    PREFIX + "plat.adapter." + platform(), "org.smtlib.solvers.Solver_z3_recent",
                    PREFIX + "plat.capabilities", "strings",
                    PREFIX + "plat.capabilities." + platform() + "-" + arch(), "-strings"));
            SolverInfo i = s.describe("plat-1.0");
            Assert.assertEquals("org.smtlib.solvers.Solver_z3_recent", i.adapterClass());
            Assert.assertEquals(Support.NO, i.capabilities().get(Capability.STRINGS));
        }
    }

    /** An executable with no solver name belongs to the default solver; with test as the default, it is an error */
    @Test
    public void executableWithoutNameBelongsToTheDefaultSolver() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        File echo = script("echoing", "while read line; do echo success; done");
        try (SmtSession s = SmtSession.open()) {
            Assume.assumeTrue("a default solver is configured", s.defaultSolver().equals("test"));
            try {
                s.newSolver(null, "--exec", echo.getPath());
                Assert.fail("started");
            } catch (SolverStartException e) {
                Assert.assertEquals(Reason.UNKNOWN_SOLVER, e.reason());
            }
        }
        try (SmtSession s = SmtSession.open("--solver", "quiet-1.0")) {
            try (SolverHandle h = s.newSolver(null, "--exec", echo.getPath())) {
                Assert.assertEquals("quiet-1.0", h.info().name());
                Assert.assertEquals(echo.getPath(), h.info().executable());
            }
            Assert.assertEquals(0, s.liveProcesses());
        }
        try (SmtSession s = SmtSession.open("--solver", "quiet-1.0", "--exec", echo.getPath())) {
            try (SolverHandle h = s.newSolver(null)) {
                Assert.assertEquals(echo.getPath(), h.info().executable());
            }
        }
    }

    /** A real solver gets commands unchecked unless --typecheck is given; the test solver always checks (#264) */
    @Test
    public void typecheckOptionGovernsRealSolvers() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        File echo = script("echoing", "while read line; do echo success; done");
        String text = "(set-info :smt-lib-version 2.6)(define-const c Int 0)";
        try (SmtSession s = SmtSession.open("--solver", "quiet-1.0", "--exec", echo.getPath());
                SolverHandle h = s.newSolver(null)) {
            RunResult r = h.run(text, null, false, null);
            Assert.assertTrue(r.errors().toString(), r.errors().isEmpty());
        }
        try (SmtSession s = SmtSession.open("--solver", "quiet-1.0", "--exec", echo.getPath(), "--typecheck");
                SolverHandle h = s.newSolver(null)) {
            assertNeeds27(h.run(text, null, false, null));
        }
        // sorts too, through run and the typed methods
        String sorts = "(set-logic QF_UF)(declare-const x Bool)(assert (and x x x))(assert (not x x))";
        for (String typecheck : new String[] { "--no-typecheck", "--typecheck" }) {
            try (SmtSession s = SmtSession.open("--solver", "quiet-1.0", "--exec", echo.getPath(), typecheck);
                    SolverHandle h = s.newSolver(null)) {
                RunResult r = h.run(sorts, null, false, null);
                IExpr.IFactory f = s.exprs();
                IResponse a = h.assertExpr(f.fcn(f.symbol("and"), f.symbol("y")));
                if (typecheck.equals("--typecheck")) {
                    Assert.assertEquals(r.errors().toString(), 1, r.errors().size());
                    Assert.assertTrue(a.isError());
                } else {
                    Assert.assertTrue(r.errors().toString(), r.errors().isEmpty());
                    Assert.assertFalse(a.isError());
                }
            }
        }
        try (SmtSession s = SmtSession.open("--no-typecheck"); SolverHandle h = s.newSolver("test")) {
            assertNeeds27(h.run(text, null, false, null));
        }
    }

    /** A solver with no jsmtlib.properties entry runs when its adapter and executable are named */
    @Test
    public void newSolverRunsByNamingItsAdapterAndExecutable() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        File echo = script("echoing", "while read line; do echo success; done");
        try (SolverHandle h = session.newSolver("brandnew-1.0", "--exec", echo.getPath(), "--adapter", "Solver_z3_recent")) {
            Assert.assertEquals("org.smtlib.solvers.Solver_z3_recent", h.info().adapterClass());
            Assert.assertEquals(echo.getPath(), h.info().executable());
        }
        try {
            session.newSolver("brandnew-1.0", "--exec", echo.getPath(), "--adapter", "NoSuchAdapter");
            Assert.fail("started");
        } catch (SolverStartException e) {
            Assert.assertEquals(Reason.ADAPTER_MISSING, e.reason());
        }
        try {
            session.newSolver("brandnew-1.0", "--adapter", "Solver_smt");
            Assert.fail("started");
        } catch (SolverStartException e) {
            Assert.assertEquals(Reason.NOT_FOUND, e.reason());
        }
        try (SmtSession s = SmtSession.open("--solver", "brandnew-1.0", "--adapter", "org.smtlib.solvers.Solver_smt",
                "--exec", echo.getPath())) {
            try (SolverHandle h = s.newSolver(null)) {
                Assert.assertEquals("org.smtlib.solvers.Solver_smt", h.info().adapterClass());
            }
        }
        try (SmtSession s = SmtSession.open()) {
            Assume.assumeTrue("a default solver is configured", s.defaultSolver().equals("test"));
        }
        try {
            SmtSession.open("--adapter", "Solver_smt").close();
            Assert.fail("opened");
        } catch (IllegalArgumentException e) {
            Assert.assertTrue(e.getMessage(), e.getMessage().contains("solver"));
        }
    }

    /** #259: the jsmtlib.properties files are read once per process; reload reads them again for later sessions */
    @Test
    public void propertiesFilesAreReadOncePerProcess() throws Exception {
        try (SmtSession a = SmtSession.open(); SmtSession b = SmtSession.open()) {
            Assert.assertSame(fileProps(a), fileProps(b));
            a.reload();
            Assert.assertNotSame(fileProps(a), fileProps(b));
            try (SmtSession c = SmtSession.open()) {
                Assert.assertSame(fileProps(a), fileProps(c));
            }
        }
    }

    private static Object fileProps(SmtSession s) throws Exception {
        java.lang.reflect.Field f = s.getClass().getDeclaredField("fileProps");
        f.setAccessible(true);
        return f.get(s);
    }

    /** #260 decision 18: a session's factories, printer and parsers are used from many threads at once, each
     *  thread also running its own solver */
    @Test
    public void factoriesAndParsersAreSharedAcrossThreads() throws Exception {
        int threads = 8;
        int rounds = 500;
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        try {
            List<Future<String>> results = new ArrayList<>();
            for (int t = 0; t < threads; t++) {
                int id = t;
                results.add(pool.submit(() -> {
                    IExpr.IFactory f = session.exprs();
                    try (SolverHandle h = session.newSolver("test")) {
                        if (h.run("(set-logic QF_LIA)", null, false, null).exitCode() != 0) return "set-logic failed";
                        for (int i = 0; i < rounds; i++) {
                            String name = "x" + id + "_" + i;
                            IExpr e = f.fcn(f.symbol("+"), f.numeral(i), f.symbol(name));
                            String expected = "(+ " + i + " " + name + ")";
                            String printed = session.printer().toString(e);
                            if (!expected.equals(printed)) return "built " + printed + ", expected " + expected;
                            IExpr parsed = session.parser(expected, null).parseExpr();
                            String reprinted = session.printer().toString(parsed);
                            if (!expected.equals(reprinted)) return "parsed " + reprinted + ", expected " + expected;
                            if (i % 50 == 0) {
                                RunResult r = h.run("(push 1)(declare-fun " + name + " () Int)(assert (> " + expected
                                        + " 0))(check-sat)(pop 1)", null, false, null);
                                if (r.exitCode() != 0) return "run: " + r.errors();
                            }
                        }
                    }
                    return null;
                }));
            }
            for (Future<String> r : results) Assert.assertNull(r.get(50, TimeUnit.SECONDS));
        } finally {
            pool.shutdownNow();
        }
    }

    @Test
    public void solverDirSettingIsUsedAndListed() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        script("fake-1.2", "exit 0");
        script("loose-1.0", "exit 0");
        File plain = tmp.newFile("plain-3.4");
        try (SmtSession s = SmtSession.open()) {
            s.setSolverDir(tmp.getRoot().getPath());
            s.setProperties(props(PREFIX + "fake.capabilities", "strings", PREFIX + "plain.capabilities", "strings"));
            // a binary whose name has no entries and no adapter class at any level is not a known solver
            Assert.assertEquals(Reason.UNKNOWN_SOLVER, s.describe("loose-1.0").problem());
            SolverInfo i = s.describe("fake-1.2");
            Assert.assertTrue(i.whyNot(), i.usable());
            Assert.assertEquals(new File(tmp.getRoot(), "fake-1.2").getPath(), new File(i.executable()).getPath());
            Assert.assertTrue(s.solvers().stream().anyMatch(x -> x.name().equals("fake-1.2")));
            Assert.assertEquals(Reason.NOT_EXECUTABLE, s.describe(plain.getName()).problem());
            Assert.assertTrue(s.solvers().stream().noneMatch(x -> x.name().equals("test")));
        }
    }

    @Test
    public void invalidArgumentsAreRejected() {
        try {
            SmtSession.open("--no-such-option");
            Assert.fail("opened");
        } catch (IllegalArgumentException e) {
            Assert.assertNotNull(e.getMessage());
        }
        try (SmtSession s = SmtSession.open("--solver", "z3-4.16.0", "--timeout", "3")) {
            Assert.assertEquals("z3-4.16.0", s.defaultSolver());
        }
    }

    // Cancel and close

    @Test
    public void cancelledHandleRefusesCommands() throws Exception {
        SolverHandle h = session.newSolver("test");
        h.cancel();
        Assert.assertEquals(SolverHandle.State.CANCELLED, h.state());
        Assert.assertTrue(h.set_logic(null, "QF_LIA").isError());
        Assert.assertTrue(session.handles().isEmpty());
        h.close();
        Assert.assertEquals(SolverHandle.State.CANCELLED, h.state());
    }

    @Test
    public void closedSessionRefusesStarts() throws Exception {
        SolverHandle h = session.newSolver("test");
        session.close();
        Assert.assertEquals(SolverHandle.State.CANCELLED, h.state());
        Assert.assertTrue(session.isClosed());
        try {
            session.newSolver("test");
            Assert.fail("started");
        } catch (SolverStartException e) {
            Assert.assertEquals(Reason.CANCELLED, e.reason());
        }
    }

    /** A solver that never answers (so its start never finishes) and that starts a process of its own:
     *  cancelAll ends both and the start fails with CANCELLED (#257) */
    @Test
    public void cancelAllDuringStartEndsTheSolverAndItsChildren() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        String marker = marker();
        Object outcome = cancelWhileRunning(script("mute-1.0", "sleep " + marker + " &\nwait"), marker);
        Assert.assertEquals(Reason.CANCELLED, outcome);
    }

    /** A solver that answers success to everything but check-sat, where it starts a process and waits on it:
     *  cancelAll ends both and check-sat answers CANCELLED */
    @Test
    public void cancelAllDuringCheckSatEndsTheSolverAndItsChildren() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        String marker = marker();
        Object outcome = cancelWhileRunning(script("slow-1.0", "while read line; do case \"$line\" in *check-sat*) sleep "
                + marker + " & wait ;; *) echo success ;; esac; done"), marker);
        Assert.assertEquals(CheckSatOutcome.CANCELLED, outcome);
    }

    /** Review finding 1: close and an exit command also end the processes the solver started */
    @Test
    public void closeAndExitEndTheSolversChildren() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        for (boolean byExit : new boolean[] { false, true }) {
            String marker = marker();
            File f = script("spawner-" + byExit, "sleep " + marker + " &\nwhile read line; do echo success; done");
            SolverHandle h = session.newSolver("spawner-1.0", "--exec", f.getPath());
            waitFor(() -> sleepRunning(marker), "the solver's child did not start");
            if (byExit) h.run("(exit)", null, false, null);
            else h.close();
            waitFor(() -> !sleepRunning(marker), "the solver's child outlived it");
        }
    }

    /** Review finding 2: cancel ends a solver whose close is waiting for an answer to exit */
    @Test
    public void cancelEndsASolverStuckInClose() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        String marker = marker();
        File f = script("deaf-1.0", "while read line; do case \"$line\" in *exit*) sleep " + marker
                + " & wait ;; *) echo success ;; esac; done");
        SolverHandle h = session.newSolver("deaf-1.0", "--exec", f.getPath());
        Thread t = new Thread(h::close);
        t.start();
        waitFor(() -> sleepRunning(marker), "the close did not reach the solver");
        session.close();
        t.join(10000);
        Assert.assertFalse("close did not return", t.isAlive());
        waitFor(() -> !sleepRunning(marker), "the solver's child outlived it");
    }

    /** Review findings 4 and 8: bad properties are a problem the session reports, not an exception */
    @Test
    public void invalidPropertiesAreReportedAsAProblem() throws Exception {
        try (SmtSession s = SmtSession.open()) {
            s.setProperties(props(PREFIX + "badcaps.capabilities", "strngs", PREFIX + "badcmd-1.0.command", ","));
            for (String name : new String[] { "badcaps-1.0", "badcmd-1.0" }) {
                Assert.assertEquals(name, Reason.INVALID_PROPERTIES, s.describe(name).problem());
                try {
                    s.newSolver(name, "--exec", "/bin/sh");
                    Assert.fail("started " + name);
                } catch (SolverStartException e) {
                    Assert.assertEquals(Reason.INVALID_PROPERTIES, e.reason());
                }
            }
            Assert.assertTrue(s.solvers().stream().anyMatch(i -> i.problem() == Reason.INVALID_PROPERTIES));
        }
    }

    /** Review finding 5: a script whose exit is not reached (an earlier command fails) leaves the handle running */
    @Test
    public void scriptStoppedBeforeItsExitLeavesTheHandleRunning() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            IResponse r = h.execute(session.parseScript("(set-logic QF_LIA)(assert y)(exit)", null));
            Assert.assertTrue(r.isError());
            Assert.assertEquals(SolverHandle.State.READY, h.state());
            Assert.assertFalse(h.push(1).isError());
            Assert.assertFalse(h.execute(session.parseScript("(exit)", null)).isError());
            Assert.assertEquals(SolverHandle.State.EXITED, h.state());
        }
    }

    /** Review finding 6: the default solver follows the properties set later, unless --solver was given */
    @Test
    public void defaultSolverFollowsTheProperties() throws Exception {
        try (SmtSession s = SmtSession.open()) {
            Assume.assumeTrue("a default solver is configured", s.defaultSolver().equals("test"));
            s.setProperties(props("org.smtlib.default-solver", "quiet-1.0"));
            Assert.assertEquals("quiet-1.0", s.defaultSolver());
        }
        try (SmtSession s = SmtSession.open("--solver", "other-2.0")) {
            s.setProperties(props("org.smtlib.default-solver", "quiet-1.0"));
            Assert.assertEquals("other-2.0", s.defaultSolver());
        }
    }

    private static void waitFor(java.util.function.BooleanSupplier condition, String message) throws Exception {
        long deadline = System.currentTimeMillis() + 10000;
        while (!condition.getAsBoolean() && System.currentTimeMillis() < deadline) Thread.sleep(50);
        Assert.assertTrue(message, condition.getAsBoolean());
    }

    /** A sleep duration that identifies this test's process */
    private static String marker() {
        return "6" + (System.nanoTime() % 100000);
    }

    /** Starts the solver and runs check-sat in another thread; once the solver's sleep process runs, cancels
     *  everything in the session. Returns the start's failure reason or check-sat's outcome. */
    private Object cancelWhileRunning(File solver, String marker) throws Exception {
        AtomicReference<Object> outcome = new AtomicReference<>();
        SmtSession c = session;
        Thread t = new Thread(() -> {
            try (SolverHandle h = c.newSolver(solver.getName(), "--exec", solver.getPath())) {
                outcome.set(h.outcomeOf(h.check_sat()));
            } catch (SolverStartException e) {
                outcome.set(e.reason());
            }
        });
        t.start();
        long deadline = System.currentTimeMillis() + 10000;
        while (!sleepRunning(marker) && System.currentTimeMillis() < deadline) Thread.sleep(50);
        Assert.assertTrue("the solver's child did not start", sleepRunning(marker));
        c.cancelAll();
        t.join(10000);
        Assert.assertFalse("the start or check-sat did not return", t.isAlive());
        Assert.assertEquals(0, c.liveProcesses());
        deadline = System.currentTimeMillis() + 5000;
        while (sleepRunning(marker) && System.currentTimeMillis() < deadline) Thread.sleep(50);
        Assert.assertFalse("the solver's child outlived it", sleepRunning(marker));
        return outcome.get();
    }

    private static boolean sleepRunning(String marker) {
        return ProcessHandle.allProcesses().anyMatch(p -> p.isAlive()
                && p.info().commandLine().map(c -> c.contains("sleep " + marker)).orElse(false));
    }

    // A real solver

    @Test
    public void realSolverAnswersFollowUpQueries() throws Exception {
        String z3 = z3();
        Assume.assumeTrue("z3-4.16.0 not present", z3 != null);
        session.close();
        session = SmtSession.open("--timeout", "10");
        SolverInfo i = session.describe(z3);
        Assert.assertTrue(i.whyNot(), i.usable());
        try (SolverHandle h = session.newSolver(z3)) {
            RunResult r = h.run("(set-option :produce-models true)(set-logic QF_LIA)(declare-fun x () Int)"
                    + "(assert (and (> x 4) (< x 6)))(check-sat)", null, false, null);
            Assert.assertEquals(r.errors().toString(), 0, r.exitCode());
            Assert.assertEquals(CheckSatOutcome.SAT, h.lastCheckSat());
            IResponse v = h.get_value(session.exprs().symbol("x"));
            Assert.assertFalse(v.isError());
            Assert.assertTrue(session.printer().toString(v), session.printer().toString(v).contains("5"));
            Assert.assertTrue(h.isAlive());
        }
        Assert.assertEquals(0, session.liveProcesses());
    }

    /** Review finding 7: a solver's error names the line of the text run, as the command line does */
    @Test
    public void solverErrorsNameTheLineOfTheTextRun() throws Exception {
        String z3 = z3();
        Assume.assumeTrue("z3-4.16.0 not present", z3 != null);
        try (SolverHandle h = session.newSolver(z3)) {
            RunResult r = h.run("(set-option :produce-models true)\n\n\n\n\n(get-value (1))", null, false, null);
            Assert.assertEquals(1, r.errors().size());
            Assert.assertTrue(r.errors().get(0).errorMsg(), r.errors().get(0).errorMsg().contains("line 6"));
        }
    }

    /** #260 stage 25: an adapter takes the same commands as a handle */
    @Test
    public void everySolverTakesTheHandleCommands() {
        Assert.assertTrue(org.smtlib.ISolverCommands.class.isAssignableFrom(org.smtlib.ISolver.class));
    }

    /** #255: the handle's run is the CLI's loop: :smt-lib-version only first or after reset, also across runs */
    @Test
    public void lateSmtLibVersionIsRejected() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            Assert.assertEquals(0, h.run("(set-info :smt-lib-version 2.6)(set-logic QF_UF)", null, false, null).exitCode());
            Assert.assertEquals(1, h.run("(set-info :smt-lib-version 2.6)", null, false, null).exitCode());
            Assert.assertEquals(0, h.run("(reset)(set-info :smt-lib-version 2.6)", null, false, null).exitCode());
        }
    }

    /** #255: comments before a command are sent to the solver and reported, as the CLI does (#42) */
    @Test
    public void commentsAreForwardedAndReported() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            RunResult r = h.run("; a note\n(set-logic QF_UF)", null, false, null);
            Assert.assertEquals(0, r.exitCode());
            Assert.assertTrue(String.valueOf(r.executed()), r.executed().get(0).command() instanceof ICommand.Icomment);
        }
    }

    /** #255: a run takes a parser (streaming input) or commands already built, as text is taken */
    @Test
    public void runTakesAParserOrCommands() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            RunResult r = h.run(session.parser("(set-logic QF_UF)(declare-fun p () Bool)", null), false, null);
            Assert.assertEquals(0, r.exitCode());
            Assert.assertEquals(2, r.executed().size());
            List<ICommand> cs = session.parseScript("(assert p)(assert q)(check-sat)", null).commands();
            r = h.run(cs, true, null);
            Assert.assertEquals(1, r.exitCode());
            Assert.assertTrue(r.stopped());
            Assert.assertTrue(r.executed().stream().noneMatch(e -> e.command() instanceof ICommand.Icheck_sat));
        }
    }

    /** Per-solver arguments: launch settings for that solver only, over the session's */
    @Test
    public void newSolverTakesPerSolverArguments() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        File argv = new File(tmp.getRoot(), "argv.txt");
        File solver = script("argv", "echo \"$@\" > '" + argv.getPath() + "'; while read line; do echo success; done");
        try (SolverHandle h = session.newSolver("argv-1.0", "--exec", solver.getPath(), "--adapter", "Solver_z3_recent",
                "--timeout", "5")) {
            Assert.assertTrue(readWhenWritten(argv), readWhenWritten(argv).contains("-t:5000"));
        }
        Files.delete(argv.toPath());
        try (SolverHandle h = session.newSolver("argv-1.0", "--exec", solver.getPath(), "--adapter", "Solver_z3_recent")) {
            Assert.assertFalse(readWhenWritten(argv), readWhenWritten(argv).contains("-t:"));
        }
        try {
            session.newSolver("argv-1.0", "--solver", "other");
            Assert.fail("accepted --solver");
        } catch (IllegalArgumentException e) {
            // the name is newSolver's first argument
        }
        try {
            session.newSolver("argv-1.0", "--timeout");
            Assert.fail("accepted a missing value");
        } catch (IllegalArgumentException e) {
            Assert.assertTrue(e.getMessage(), e.getMessage().contains("--timeout"));
        }
    }

    /** A listener given to newSolver replaces the session's listeners for that solver */
    @Test
    public void newSolverListenerReplacesTheSessions() throws Exception {
        List<String> sessionErrors = new ArrayList<>();
        List<String> solverErrors = new ArrayList<>();
        session.addListener(new Collect(sessionErrors));
        try (SolverHandle h = session.newSolver("test", new Collect(solverErrors))) {
            h.run("(set-logic QF_UF)(assert", null, false, null);
        }
        Assert.assertFalse(solverErrors.isEmpty());
        Assert.assertEquals(List.of(), sessionErrors);
        try (SolverHandle h = session.newSolver("test", (Log.IListener) null)) {
            h.run("(set-logic QF_UF)(assert", null, false, null);
        }
        Assert.assertFalse(sessionErrors.isEmpty());
    }

    /** The file's text, once the process has written it */
    private static String readWhenWritten(File f) throws Exception {
        for (int i = 0; i < 100 && !f.exists(); i++) Thread.sleep(50);
        return Files.readString(f.toPath());
    }

    /** Collects error messages */
    private static final class Collect implements Log.IListener {
        final List<String> errors;
        Collect(List<String> errors) { this.errors = errors; }
        @Override public void logOut(String msg) {}
        @Override public void logOutNoln(String msg) {}
        @Override public void logOut(IResponse result) {}
        @Override public void logError(String msg) { errors.add(msg); }
        @Override public void logError(IResponse.IError result) { errors.add(result.errorMsg()); }
        @Override public void logDiag(String msg) {}
        @Override public void indent(String chars) {}
    }
}
