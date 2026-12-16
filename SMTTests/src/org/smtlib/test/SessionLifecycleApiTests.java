/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.test;

import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Properties;
import java.util.concurrent.TimeUnit;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;
import org.junit.rules.Timeout;
import org.smtlib.IParser;
import org.smtlib.IPos;
import org.smtlib.IResponse;
import org.smtlib.Log;
import org.smtlib.RunResult;
import org.smtlib.SMT;
import org.smtlib.SmtSession;
import org.smtlib.SolverHandle;
import org.smtlib.SolverHandle.State;
import org.smtlib.SolverStartException;
import org.smtlib.solvers.Solver_test;

/** The life of a solver handle and its session when things go wrong (#177, #260): a solver process that
 *  stops or hangs, a cancel during a command, adapters whose exit or forceExit throws, waits that are
 *  interrupted, input that cannot be read, and what an adapter logs reaching the session's listeners.
 *  The stand-in solver is StubSolver, answering from a file of replies. */
public class SessionLifecycleApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);
    @Rule public TemporaryFolder tmp = new TemporaryFolder();

    private static final String JAVA = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
    private static final String ME = SessionLifecycleApiTests.class.getName();

    private SmtSession session;

    @Before
    public void open() {
        session = SmtSession.open();
    }

    @After
    public void close() {
        Thread.interrupted(); // a test's interrupt must not reach the next
        session.close();
        Assert.assertEquals("solver processes left running", 0, session.liveProcesses());
    }

    /** Makes "stub" a solver run by StubSolver with the given replies (the first answers the adapter's
     *  priming command) */
    private void stub(String... replies) throws IOException {
        Path f = tmp.newFile().toPath();
        Files.write(f, List.of(replies));
        Properties p = new Properties();
        p.setProperty("org.smtlib.solver_stub.command",
                JAVA + ",-cp," + System.getProperty("java.class.path") + ",org.smtlib.test.StubSolver," + f);
        p.setProperty("org.smtlib.solver_stub.adapter", "org.smtlib.solvers.Solver_smt");
        session.setProperties(p);
    }

    private IResponse run(SolverHandle h, String command) throws Exception {
        IParser p = session.parser(command, null);
        return h.execute(p.parseCommand());
    }

    @Test
    public void aRunningProcessIsLive() throws Exception {
        stub("success", "success");
        try (SolverHandle h = session.newSolver("stub")) {
            Assert.assertEquals(State.READY, h.state());
            Assert.assertTrue(h.isAlive());
            Assert.assertEquals(1, session.liveProcesses());
            Assert.assertTrue(run(h, "(set-logic QF_UF)").isOK());
        }
        Assert.assertEquals(0, session.liveProcesses());
    }

    /** A solver process that stops: the command's error, and then the handle's state */
    @Test
    public void aProcessThatStopsHasFailed() throws Exception {
        stub("success", "<<exit 1>>");
        SolverHandle h = session.newSolver("stub");
        IResponse r = run(h, "(set-logic QF_UF)");
        Assert.assertTrue(String.valueOf(r), r.isError());
        long end = System.currentTimeMillis() + 5000;
        while (h.state() != State.FAILED && System.currentTimeMillis() < end) Thread.sleep(20);
        Assert.assertEquals(State.FAILED, h.state());
        Assert.assertFalse(h.isAlive());
        h.close();
        Assert.assertEquals(State.EXITED, h.state());
    }

    /** A cancel while a command waits for a solver that does not answer ends the command with an error */
    @Test
    public void aCancelEndsACommandInProgress() throws Exception {
        stub("success", "<<sleep 30000>>");
        SolverHandle h = session.newSolver("stub");
        Thread canceller = new Thread(() -> {
            try {
                long end = System.currentTimeMillis() + 10000;
                while (h.state() != State.BUSY && System.currentTimeMillis() < end) Thread.sleep(10);
                Thread.sleep(100);
            } catch (InterruptedException e) {
                return;
            }
            h.cancel();
        });
        canceller.start();
        IResponse r = run(h, "(set-logic QF_UF)");
        canceller.join();
        Assert.assertEquals("the solver was cancelled", ((IResponse.IError) r).errorMsg());
        Assert.assertEquals(State.CANCELLED, h.state());
        Assert.assertFalse(h.isAlive());
    }

    /** An adapter whose exit throws */
    public static class ThrowingExit extends Solver_test {
        public ThrowingExit(SMT.Configuration config, String exec) { super(config, exec); }
        @Override public IResponse exit() { throw new IllegalStateException("exit blew up"); }
    }

    /** An adapter whose forceExit throws */
    public static class ThrowingForceExit extends Solver_test {
        public ThrowingForceExit(SMT.Configuration config, String exec) { super(config, exec); }
        @Override public void forceExit() { throw new IllegalStateException("forceExit blew up"); }
    }

    /** A close or cancel ends the handle even if the adapter's exit or forceExit throws */
    @Test
    public void endingSurvivesAThrowingAdapter() throws Exception {
        SolverHandle h = session.newSolver("stand-1.0", "--exec", JAVA, "--adapter", ME + "$ThrowingExit");
        h.close();
        Assert.assertEquals(State.EXITED, h.state());
        h = session.newSolver("stand-1.0", "--exec", JAVA, "--adapter", ME + "$ThrowingForceExit");
        h.cancel();
        Assert.assertEquals(State.CANCELLED, h.state());
        Assert.assertEquals(List.of(), session.handles());
    }

    /** Closing while the thread is interrupted: the process is still ended, and the interrupt is kept */
    @Test
    public void anInterruptedCloseKeepsTheInterrupt() throws Exception {
        stub("success", "success", "success");
        SolverHandle h = session.newSolver("stub");
        Thread.currentThread().interrupt();
        h.close();
        Assert.assertTrue("the interrupt is kept", Thread.interrupted());
        Assert.assertEquals(0, session.liveProcesses());

        h = session.newSolver("stub");
        Assert.assertEquals(1, session.liveProcesses());
        Thread.currentThread().interrupt();
        session.close();
        Assert.assertTrue("the interrupt is kept", Thread.interrupted());
        Assert.assertEquals(0, session.liveProcesses());
    }

    /** Input that cannot be read ends the run with an error */
    @Test
    public void unreadableInputEndsTheRun() throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        InputStream failing = new InputStream() {
            @Override public int read() throws IOException { throw new IOException("the disk is gone"); }
        };
        IParser p = config.smtFactory.createParser(config, config.smtFactory.createSource(config, failing, "failing"));
        try (SolverHandle h = session.newSolver("test")) {
            RunResult r = h.run(p, false, null);
            Assert.assertEquals(2, r.exitCode());
            Assert.assertEquals(1, r.errors().size());
            Assert.assertTrue(r.errors().get(0).errorMsg(), r.errors().get(0).errorMsg().startsWith("IOException reading input: "));
            Assert.assertTrue(r.stopped());
        }
    }

    /** An adapter that logs one of each kind of message when asked to check */
    public static class LoggingSolver extends Solver_test {
        public LoggingSolver(SMT.Configuration config, String exec) { super(config, exec); }
        @Override public IResponse check_sat() {
            smtConfig.log.logOut("out");
            smtConfig.log.logOutNoln("out-no-line");
            smtConfig.log.logError("error");
            smtConfig.log.logWarning(null, "warning");
            smtConfig.log.indent("> ");
            smtConfig.log.logOut(smtConfig.responseFactory.unknown());
            return super.check_sat();
        }
    }

    /** What an adapter logs reaches the session's listeners */
    @Test
    public void whatAnAdapterLogsReachesTheListeners() throws Exception {
        List<String> seen = new ArrayList<>();
        session.addListener(new Log.IListener() {
            @Override public void logOut(String msg) { seen.add("out " + msg); }
            @Override public void logOutNoln(String msg) { seen.add("outNoln " + msg); }
            @Override public void logOut(IResponse result) { seen.add("response " + result); }
            @Override public void logError(String msg) { seen.add("error " + msg); }
            @Override public void logError(IResponse.IError result) { seen.add("errorResponse " + result.errorMsg()); }
            @Override public void logDiag(String msg) { seen.add("diag " + msg); }
            @Override public void logWarning(IPos pos, String msg) { seen.add("warning " + msg); }
            @Override public void indent(String chars) { seen.add("indent " + chars); }
        });
        try (SolverHandle h = session.newSolver("stand-1.0", "--exec", JAVA, "--adapter", ME + "$LoggingSolver")) {
            Assert.assertTrue(run(h, "(set-logic QF_UF)").isOK());
            seen.clear();
            run(h, "(check-sat)");
        }
        Assert.assertEquals(List.of("out out", "outNoln out-no-line", "error error", "warning warning", "indent > ",
                "response unknown"), seen.subList(0, Math.min(6, seen.size())));
    }

    /** An adapter class that is not there */
    @Test
    public void aMissingAdapterClass() {
        try {
            session.newSolver("stand-1.0", "--exec", JAVA, "--adapter", "org.smtlib.test.NoSuchAdapter").close();
            Assert.fail("started");
        } catch (SolverStartException e) {
            Assert.assertEquals(SolverStartException.Reason.ADAPTER_MISSING, e.reason());
            Assert.assertTrue(e.getMessage(), e.getMessage().contains("org.smtlib.test.NoSuchAdapter"));
        }
    }
}
