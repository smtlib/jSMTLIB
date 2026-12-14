package org.smtlib.test;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;

import org.junit.Assert;
import org.junit.Assume;
import org.junit.Test;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.SMT;

/**
 * SMT.keepSolverRunning and SMT.submit (#224): the solver an exec() started stays, with its state, for
 * further commands, which are processed as script commands are. Stays a JUnit test: the API has no
 * command-line form.
 */
public class KeepSolverRunningApiTests {

    /** An SMT whose output goes to buf */
    private static SMT capturing(ByteArrayOutputStream buf, String... args) {
        SMT smt = new SMT();
        PrintStream out = new PrintStream(buf, true, StandardCharsets.UTF_8);
        smt.smtConfig.stdout = out;
        smt.smtConfig.stderr = out;
        smt.smtConfig.log.setChannels(out, out);
        Assert.assertEquals(0, smt.processCommandLine(args, smt.smtConfig));
        return smt;
    }

    private static String text(ByteArrayOutputStream buf) {
        return buf.toString(StandardCharsets.UTF_8).replace("\r\n", "\n");
    }

    @Test
    public void stateIsKeptForFurtherCommands() {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "test", "-q");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_UF)(declare-fun p () Bool)(assert p)(check-sat)";
        Assert.assertEquals(0, smt.exec());
        Assert.assertEquals("unknown\n", text(buf));
        buf.reset();
        // p is still declared: no error
        Assert.assertEquals(0, smt.submit("(assert (not p))(check-sat)"));
        Assert.assertEquals("unknown\n", text(buf));
        buf.reset();
        Assert.assertEquals(1, smt.submit("(assert q)"));
        Assert.assertTrue(text(buf), text(buf).contains("Unknown constant symbol q"));
        smt.cleanup();
    }

    @Test
    public void withoutKeepSolverThereIsNoSolver() {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "test", "-q");
        smt.smtConfig.text = "(set-logic QF_UF)";
        Assert.assertEquals(0, smt.exec());
        Assert.assertEquals(1, smt.submit("(check-sat)"));
        Assert.assertTrue(text(buf), text(buf).contains("There is no solver"));
    }

    @Test
    public void cleanupEndsTheKeptSolver() {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "test", "-q");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_UF)";
        Assert.assertEquals(0, smt.exec());
        smt.cleanup();
        Assert.assertEquals(1, smt.submit("(check-sat)"));
        Assert.assertTrue(text(buf), text(buf).contains("There is no solver"));
    }

    @Test
    public void exitInTheScriptEndsTheSolver() {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "test", "-q");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_UF)(exit)";
        Assert.assertEquals(0, smt.exec());
        Assert.assertEquals(1, smt.submit("(check-sat)"));
        smt.cleanup();
    }

    @Test
    public void secondExecStartsAFreshSolver() {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "test", "-q");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_UF)(declare-fun p () Bool)";
        Assert.assertEquals(0, smt.exec());
        // The kept solver is ended: p is no longer declared, and no logic is set
        smt.smtConfig.text = "(set-logic QF_UF)(assert p)";
        Assert.assertEquals(1, smt.exec());
        Assert.assertTrue(text(buf), text(buf).contains("Unknown constant symbol p"));
        smt.cleanup();
    }

    @Test
    public void realSolverGivesModelValues() {
        String dir = System.getenv("SMT_SOLVER_DIR");
        Assume.assumeTrue("z3-4.16.0 not present", dir != null && new File(dir, "z3-4.16.0").exists());
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "z3-4.16.0", "-q", "--set-option", ":produce-models true");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_LIA)(declare-fun x () Int)(assert (= x 7))(check-sat)";
        Assert.assertEquals(0, smt.exec());
        Assert.assertEquals("sat\n", text(buf));
        buf.reset();
        Assert.assertEquals(0, smt.submit("(get-value (x))"));
        Assert.assertEquals("((x 7))\n", text(buf));
        smt.cleanup();
    }

    /** submit(ICommand...) runs API-built commands as submit(String) runs parsed ones */
    @Test
    public void commandsContinueTheSession() {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "test", "-q");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_UF)(declare-fun p () Bool)";
        Assert.assertEquals(0, smt.exec());
        IExpr.IFactory f = smt.smtConfig.exprFactory;
        ICommand.IFactory cf = smt.smtConfig.commandFactory;
        Assert.assertEquals(0, smt.submit(cf.assertCommand(f.symbol("p")), cf.check_sat()));
        Assert.assertEquals("unknown\n", text(buf));
        buf.reset();
        Assert.assertEquals(0, smt.submit());
        Assert.assertEquals("", text(buf));
        smt.cleanup();
    }

    /** An illegal API-built command is reported as an error with exit code 1, and the session goes on */
    @Test
    public void anIllegalCommandIsReported() {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "test", "-q");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_UF)";
        Assert.assertEquals(0, smt.exec());
        IExpr.IFactory f = smt.smtConfig.exprFactory;
        ICommand.IFactory cf = smt.smtConfig.commandFactory;
        Assert.assertEquals(1, smt.submit(cf.pop(f.numeral(5))));
        Assert.assertTrue(text(buf), text(buf).contains("The argument to a pop command is too large: 5"));
        buf.reset();
        Assert.assertEquals(1, smt.submit(cf.assertCommand(f.symbol("q"))));
        Assert.assertTrue(text(buf), text(buf).contains("Unknown constant symbol q"));
        buf.reset();
        Assert.assertEquals(1, smt.submit(cf.assertCommand(f.symbol("true")), null));
        Assert.assertTrue(text(buf), text(buf).contains("A command to submit is null"));
        buf.reset();
        // the session goes on
        Assert.assertEquals(0, smt.submit(cf.check_sat()));
        Assert.assertEquals("unknown\n", text(buf));
        smt.cleanup();
    }

    @Test
    public void anExitCommandEndsTheSolver() {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "test", "-q");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_UF)";
        Assert.assertEquals(0, smt.exec());
        ICommand.IFactory cf = smt.smtConfig.commandFactory;
        Assert.assertEquals(0, smt.submit(cf.exit()));
        Assert.assertEquals(1, smt.submit(cf.check_sat()));
        Assert.assertTrue(text(buf), text(buf).contains("There is no solver"));
    }

    /** A submitted sequence halts at its first error; the solver keeps running */
    @Test
    public void aSequenceHaltsAtItsFirstError() {
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "test", "-q");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_UF)(declare-fun p () Bool)";
        Assert.assertEquals(0, smt.exec());
        // a parse error
        Assert.assertEquals(1, smt.submit("(assert p))(check-sat)"));
        Assert.assertFalse(text(buf), text(buf).contains("unknown"));
        buf.reset();
        // an error from the solver, as text and as commands
        Assert.assertEquals(1, smt.submit("(assert q)(check-sat)"));
        Assert.assertTrue(text(buf), text(buf).contains("Unknown constant symbol q"));
        Assert.assertFalse(text(buf), text(buf).contains("unknown"));
        buf.reset();
        IExpr.IFactory f = smt.smtConfig.exprFactory;
        ICommand.IFactory cf = smt.smtConfig.commandFactory;
        Assert.assertEquals(1, smt.submit(cf.assertCommand(f.symbol("q")), cf.check_sat()));
        Assert.assertFalse(text(buf), text(buf).contains("unknown"));
        buf.reset();
        // the solver is still running
        Assert.assertEquals(0, smt.submit(cf.check_sat()));
        Assert.assertEquals("unknown\n", text(buf));
        smt.cleanup();
    }

    /** With a real solver, an error the solver returns halts the sequence, and the solver keeps running */
    @Test
    public void aRealSolverErrorHaltsTheSequence() {
        String dir = System.getenv("SMT_SOLVER_DIR");
        Assume.assumeTrue("z3-4.16.0 not present", dir != null && new File(dir, "z3-4.16.0").exists());
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        SMT smt = capturing(buf, "--solver", "z3-4.16.0", "-q");
        smt.keepSolverRunning = true;
        smt.smtConfig.text = "(set-logic QF_LIA)(declare-fun x () Int)";
        Assert.assertEquals(0, smt.exec());
        // z3 rejects get-unsat-core: :produce-unsat-cores is not set
        Assert.assertEquals(1, smt.submit("(check-sat)(get-unsat-core)(assert (> x 0))(check-sat)"));
        Assert.assertTrue(text(buf), text(buf).startsWith("sat\n"));
        Assert.assertTrue(text(buf), text(buf).contains("unsat core construction is not enabled"));
        Assert.assertFalse(text(buf), text(buf).contains("\nsat\n"));
        buf.reset();
        Assert.assertEquals(0, smt.submit("(check-sat)"));
        Assert.assertEquals("sat\n", text(buf));
        smt.cleanup();
    }
}
