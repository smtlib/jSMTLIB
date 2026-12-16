package org.smtlib.test;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.PrintStream;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.AbstractSolver;
import org.smtlib.ICommand;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.RunResult;
import org.smtlib.SMT;
import org.smtlib.SmtSession;
import org.smtlib.SolverHandle;
import org.smtlib.solvers.Solver_smt;
import org.smtlib.solvers.Solver_test;

/** set-info :smt-lib-version must be the first command since the solver started or was reset. The solver
 *  enforces this, so the command line, a SolverHandle and direct use of an ISolver agree (#207 S1); the
 *  command line is tests/version/err_version_smtlibVersionNotFirst.tst. */
public class SmtlibVersionPlacementApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private static final String MISPLACED =
            "The :smt-lib-version attribute may only be set as the first command of a script, or immediately after a reset command";

    private static SMT.Configuration config() {
        SMT.Configuration config = new SMT.Configuration();
        PrintStream quiet = new PrintStream(new ByteArrayOutputStream());
        config.log.setChannels(quiet, quiet);
        config.stdout = quiet;
        config.stderr = quiet;
        return config;
    }

    private static ICommand parse(SMT.Configuration config, String text) throws Exception {
        return config.smtFactory.createParser(config, config.smtFactory.createSource(text, null)).parseCommand();
    }

    private static IResponse run(SMT.Configuration config, ISolver solver, String text) throws Exception {
        return solver.execute(parse(config, text));
    }

    private static void assertMisplaced(IResponse r) {
        Assert.assertTrue(String.valueOf(r), r instanceof IResponse.IError);
        Assert.assertEquals(MISPLACED, ((IResponse.IError)r).errorMsg());
    }

    /** The rule, checked through solver.execute */
    private static void checkRule(SMT.Configuration config, ISolver solver) throws Exception {
        Assert.assertTrue(run(config, solver, "(set-info :smt-lib-version 2.6)").isOK());
        Assert.assertTrue(run(config, solver, "(set-info :smt-lib-version 2.7)").isOK());
        Assert.assertTrue(run(config, solver, "(set-logic QF_UF)").isOK());
        assertMisplaced(run(config, solver, "(set-info :smt-lib-version 2.6)"));
        Assert.assertTrue(run(config, solver, "(reset)").isOK());
        Assert.assertTrue(run(config, solver, "(set-info :smt-lib-version 2.6)").isOK());
        Assert.assertTrue(run(config, solver, "(set-info :status sat)").isOK());
        assertMisplaced(run(config, solver, "(set-info :smt-lib-version 2.6)"));
    }

    @Test
    public void testSolver() throws Exception {
        SMT.Configuration config = config();
        Solver_test solver = new Solver_test(config, "test");
        solver.start();
        checkRule(config, solver);
    }

    /** A solver run as a process (AbstractSolver), here a stub that answers success */
    private static Solver_smt processSolver(SMT.Configuration config) {
        String javaBin = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
        return new Solver_smt(config, new String[]{ javaBin, "-cp", System.getProperty("java.class.path"),
                "org.smtlib.test.FlatAnswerProcess" });
    }

    @Test
    public void processSolver() throws Exception {
        SMT.Configuration config = config();
        Solver_smt solver = processSolver(config);
        Assert.assertTrue(solver.start().isOK());
        try {
            checkRule(config, solver);
        } finally {
            solver.exit();
        }
    }

    @Test
    public void pipelinedCommandCounts() throws Exception {
        SMT.Configuration config = config();
        Solver_smt solver = processSolver(config);
        Assert.assertTrue(solver.start().isOK());
        try {
            IResponse r = solver.sendPipelined(parse(config, "(set-logic QF_UF)"));
            Assert.assertTrue(String.valueOf(r), r instanceof AbstractSolver.Pending || r.isOK());
            assertMisplaced(run(config, solver, "(set-info :smt-lib-version 2.6)"));
        } finally {
            solver.exit();
        }
    }

    /** sendPipelined, called directly: a command's response is pending until read, and a misplaced
     *  :smt-lib-version is refused at once, as it is unpipelined */
    @Test
    public void pipelinedResponsesAndAMisplacedVersion() throws Exception {
        SMT.Configuration config = config();
        Solver_smt solver = processSolver(config);
        Assert.assertTrue(solver.start().isOK());
        try {
            IResponse r = solver.sendPipelined(parse(config, "(set-logic QF_UF)"));
            Assert.assertTrue(String.valueOf(r), r instanceof AbstractSolver.Pending);
            AbstractSolver.Pending p = (AbstractSolver.Pending) r;
            // nothing has read the solver's output since the command was sent
            Assert.assertFalse(p.isReady());
            Assert.assertFalse(p.isOK());
            Assert.assertFalse(p.isError());
            Assert.assertNull(p.response());
            Assert.assertEquals("<pending>", p.toString());
            try {
                p.accept(new org.smtlib.IVisitor.TreeVisitor<Void>());
                Assert.fail("a pending response was visited");
            } catch (org.smtlib.IVisitor.VisitorException e) {
                Assert.assertEquals("A pipelined response has not been read yet", e.getMessage());
            }
            assertMisplaced(solver.sendPipelined(parse(config, "(set-info :smt-lib-version 2.6)")));
            solver.readPipelined(true);
            Assert.assertTrue(p.isReady());
            Assert.assertTrue(String.valueOf(p.response()), p.response().isOK());
            Assert.assertEquals("success", p.toString());
        } finally {
            solver.exit();
        }
    }

    @Test
    public void solverHandle() throws Exception {
        try (SmtSession session = SmtSession.open(); SolverHandle h = session.start("test")) {
            RunResult r = h.run("(set-logic QF_LIA)(set-info :smt-lib-version 2.6)", null, false, null);
            Assert.assertEquals(r.errors().toString(), 1, r.errors().size());
            Assert.assertEquals(MISPLACED, r.errors().get(0).errorMsg());
            r = h.run("(reset)(set-info :smt-lib-version 2.6)", null, false, null);
            Assert.assertEquals(r.errors().toString(), 0, r.errors().size());
        }
    }
}
