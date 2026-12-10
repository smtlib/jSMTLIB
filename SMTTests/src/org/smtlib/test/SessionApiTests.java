package org.smtlib.test;

import java.io.File;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;
import java.util.Properties;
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
import org.smtlib.RunOptions;
import org.smtlib.RunResult;
import org.smtlib.SessionOptions;
import org.smtlib.SmtSession;
import org.smtlib.SolverHandle;
import org.smtlib.SolverInfo;
import org.smtlib.SolverStartException;
import org.smtlib.SolverStartException.Reason;
import org.smtlib.StartOptions;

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
        try (SolverHandle h = session.start("test")) {
            Assert.assertEquals(SolverHandle.State.READY, h.state());
            RunResult r = h.run(SCRIPT, "t.smt2", RunOptions.defaults());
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
        RunOptions.CommandListener l = new RunOptions.CommandListener() {
            @Override public void executed(ICommand c, IResponse r) { seen.add(r.isError() ? "error" : "ok"); }
            @Override public void rejected(ICommand c, IResponse.IError e) { seen.add("rejected"); }
        };
        try (SolverHandle h = session.start("test")) {
            RunResult r = h.run(text, null, RunOptions.defaults().withListener(l));
            Assert.assertEquals(1, r.exitCode());
            Assert.assertEquals(2, r.errors().size());
            Assert.assertFalse(r.stopped());
            Assert.assertEquals(List.of("ok", "error", "ok", "ok", "rejected"), seen);
        }
        seen.clear();
        try (SolverHandle h = session.start("test")) {
            RunResult r = h.run(text, null, RunOptions.defaults().withListener(l).withStopAtFirstError(true));
            Assert.assertTrue(r.stopped());
            Assert.assertEquals(List.of("ok", "error"), seen);
        }
    }

    @Test
    public void handleTakesCommandsBuiltWithTheSessionFactories() throws Exception {
        IExpr.IFactory f = session.exprs();
        try (SolverHandle h = session.start("test")) {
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
        SolverHandle h = session.start("test");
        h.run("(exit)(set-logic QF_LIA)", null, RunOptions.defaults());
        Assert.assertEquals(SolverHandle.State.EXITED, h.state());
        Assert.assertTrue(h.push(1).isError());
        Assert.assertTrue(session.handles().isEmpty());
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
        try (SmtSession s = SmtSession.open(SessionOptions.defaults().withListener(new Collect(errors)))) {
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
            session.start("no-such-solver-1.0");
            Assert.fail("started");
        } catch (SolverStartException e) {
            Assert.assertEquals(Reason.UNKNOWN_SOLVER, e.reason());
            Assert.assertEquals(i, e.info());
        }
    }

    @Test
    public void knownSolverWithMissingExecutableIsNotFound() throws Exception {
        try (SmtSession s = SmtSession.open(SessionOptions.defaults().withProperties(
                props(PREFIX + "ghost.exec", tmp.getRoot() + "/ghost-1.0")))) {
            Assert.assertEquals(Reason.NOT_FOUND, s.describe("ghost").problem());
        }
    }

    @Test
    public void missingAdapterClassIsReported() throws Exception {
        try (SmtSession s = SmtSession.open(SessionOptions.defaults().withProperties(
                props(PREFIX + "odd.adapter", "no.such.Adapter")))) {
            Assert.assertEquals(Reason.ADAPTER_MISSING, s.describe("odd").problem());
            try {
                s.start("odd");
                Assert.fail("started");
            } catch (SolverStartException e) {
                Assert.assertEquals(Reason.ADAPTER_MISSING, e.reason());
            }
        }
    }

    @Test
    public void aliasesResolveToTheirTarget() throws Exception {
        try (SmtSession s = SmtSession.open(SessionOptions.defaults().withProperties(
                props(PREFIX + "checker.alias", "middle", PREFIX + "middle.alias", "test")))) {
            SolverInfo i = s.describe("checker");
            Assert.assertEquals("test", i.canonicalName());
            Assert.assertTrue(i.usable());
            try (SolverHandle h = s.start("checker")) {
                Assert.assertEquals(0, h.run(SCRIPT, null, RunOptions.defaults()).exitCode());
            }
        }
    }

    @Test
    public void aliasCycleIsReported() throws Exception {
        try (SmtSession s = SmtSession.open(SessionOptions.defaults().withProperties(
                props(PREFIX + "a.alias", "b", PREFIX + "b.alias", "a")))) {
            Assert.assertEquals(Reason.UNKNOWN_SOLVER, s.describe("a").problem());
        }
    }

    @Test
    public void architectureKeyOverridesPlatformKey() throws Exception {
        String root = tmp.getRoot().getPath();
        try (SmtSession s = SmtSession.open(SessionOptions.defaults().withProperties(props(
                PREFIX + "multi.exec", root + "/plain",
                PREFIX + "multi.exec." + platform(), root + "/os",
                PREFIX + "multi.exec." + platform() + "-" + arch(), root + "/arch")))) {
            Assert.assertEquals(root + "/arch", s.describe("multi").executable());
        }
    }

    @Test
    public void solverDirSettingIsUsedAndListed() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        script("fake-1.2", "exit 0");
        File plain = tmp.newFile("plain-3.4");
        try (SmtSession s = SmtSession.open(SessionOptions.defaults().withSolverDir(tmp.getRoot().getPath()))) {
            SolverInfo i = s.describe("fake-1.2");
            Assert.assertTrue(i.whyNot(), i.usable());
            Assert.assertEquals(new File(tmp.getRoot(), "fake-1.2").getPath(), new File(i.executable()).getPath());
            Assert.assertTrue(s.solvers().stream().anyMatch(x -> x.name().equals("fake-1.2")));
            Assert.assertEquals(Reason.NOT_EXECUTABLE, s.describe(plain.getName()).problem());
            Assert.assertTrue(s.solvers().stream().noneMatch(x -> x.name().equals("test")));
        }
    }

    @Test
    public void childInheritsSettingsAndCanOverrideThem() throws Exception {
        Assume.assumeFalse("shell scripts", WINDOWS);
        script("fake-1.2", "exit 0");
        try (SmtSession s = SmtSession.open(SessionOptions.defaults().withSolverDir(tmp.getRoot().getPath()))) {
            SmtSession c = s.child(SessionOptions.defaults());
            Assert.assertEquals(tmp.getRoot().getPath(), c.solverDir());
            Assert.assertTrue(c.describe("fake-1.2").usable());
            SmtSession d = s.child(SessionOptions.defaults().withSolverDir(tmp.newFolder("empty").getPath()));
            Assert.assertFalse(d.describe("fake-1.2").usable());
        }
    }

    @Test
    public void invalidArgumentsAreRejected() {
        try {
            SmtSession.open(SessionOptions.fromArgs("--no-such-option"));
            Assert.fail("opened");
        } catch (IllegalArgumentException e) {
            Assert.assertNotNull(e.getMessage());
        }
        try (SmtSession s = SmtSession.open(SessionOptions.fromArgs("--solver", "z3-4.16.0", "--timeout", "3"))) {
            Assert.assertEquals("z3-4.16.0", s.defaultSolver());
        }
    }

    // Cancel and close

    @Test
    public void cancelledHandleRefusesCommands() throws Exception {
        SolverHandle h = session.start("test");
        h.cancel();
        Assert.assertEquals(SolverHandle.State.CANCELLED, h.state());
        Assert.assertTrue(h.set_logic(null, "QF_LIA").isError());
        Assert.assertTrue(session.handles().isEmpty());
        h.close();
        Assert.assertEquals(SolverHandle.State.CANCELLED, h.state());
    }

    @Test
    public void closedSessionRefusesStarts() throws Exception {
        SmtSession c = session.child(SessionOptions.defaults());
        SolverHandle h = c.start("test");
        session.close();
        Assert.assertEquals(SolverHandle.State.CANCELLED, h.state());
        Assert.assertTrue(c.isClosed());
        try {
            c.start("test");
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

    /** A sleep duration that identifies this test's process */
    private static String marker() {
        return "6" + (System.nanoTime() % 100000);
    }

    /** Starts the solver in a child session and runs check-sat in another thread; once the solver's sleep
     *  process runs, cancels the child session. Returns the start's failure reason or check-sat's outcome. */
    private Object cancelWhileRunning(File solver, String marker) throws Exception {
        AtomicReference<Object> outcome = new AtomicReference<>();
        SmtSession c = session.child(SessionOptions.defaults());
        Thread t = new Thread(() -> {
            try (SolverHandle h = c.start(solver.getName(), StartOptions.defaults().withExecutable(solver.getPath()))) {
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
        SolverInfo i = session.describe(z3);
        Assert.assertTrue(i.whyNot(), i.usable());
        try (SolverHandle h = session.start(z3, StartOptions.defaults().withTimeout(10.0))) {
            RunResult r = h.run("(set-option :produce-models true)(set-logic QF_LIA)(declare-fun x () Int)"
                    + "(assert (and (> x 4) (< x 6)))(check-sat)", null, RunOptions.defaults());
            Assert.assertEquals(r.errors().toString(), 0, r.exitCode());
            Assert.assertEquals(CheckSatOutcome.SAT, h.lastCheckSat());
            IResponse v = h.get_value(session.exprs().symbol("x"));
            Assert.assertFalse(v.isError());
            Assert.assertTrue(session.printer().toString(v), session.printer().toString(v).contains("5"));
            Assert.assertTrue(h.isAlive());
        }
        Assert.assertEquals(0, session.liveProcesses());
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
