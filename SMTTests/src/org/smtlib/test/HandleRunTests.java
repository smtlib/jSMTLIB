package org.smtlib.test;

import java.io.File;
import java.util.List;
import java.util.concurrent.TimeUnit;

import org.junit.After;
import org.junit.Assert;
import org.junit.Assume;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IResponse;
import org.smtlib.RunResult;
import org.smtlib.SmtSession;
import org.smtlib.SolverHandle;

/**
 * A handle keeps its solver, with its state, for further runs until it is closed (#260 stage 26; formerly
 * SMT.keepSolverRunning and SMT.submit, #224). Follow-up runs stop at their first error.
 */
public class HandleRunTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private SmtSession session;

    @Before
    public void setUp() {
        session = SmtSession.open("-q");
    }

    @After
    public void tearDown() {
        session.close();
    }

    /** The responses other than errors, printed */
    private List<String> responses(RunResult r) {
        return r.executed().stream().map(RunResult.Executed::response).filter(x -> !x.isError())
                .map(x -> session.printer().toString(x)).toList();
    }

    private static String errors(RunResult r) {
        return r.errors().stream().map(IResponse.IError::errorMsg).toList().toString();
    }

    private static boolean z3Present() {
        String dir = System.getenv("SMT_SOLVER_DIR");
        return dir != null && new File(dir, "z3-4.16.0").exists();
    }

    @Test
    public void stateIsKeptForFurtherRuns() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            Assert.assertEquals(0, h.run("(set-logic QF_UF)(declare-fun p () Bool)(assert p)", null, false, null).exitCode());
            RunResult r = h.run("(assert (not p))(check-sat)", null, true, null);
            Assert.assertEquals(0, r.exitCode());
            Assert.assertTrue(responses(r).toString(), responses(r).contains("unknown"));
            r = h.run("(assert q)", null, true, null);
            Assert.assertEquals(1, r.exitCode());
            Assert.assertTrue(errors(r), errors(r).contains("Unknown constant symbol q"));
        }
    }

    @Test
    public void realSolverGivesModelValues() throws Exception {
        Assume.assumeTrue("z3-4.16.0 not present", z3Present());
        try (SolverHandle h = session.newSolver("z3-4.16.0", "--set-option", ":produce-models true")) {
            RunResult r = h.run("(set-logic QF_LIA)(declare-fun x () Int)(assert (= x 7))(check-sat)", null, false, null);
            Assert.assertEquals(List.of("sat"), responses(r).stream().filter(x -> !x.equals("success")).toList());
            r = h.run("(get-value (x))", null, true, null);
            Assert.assertEquals(0, r.exitCode());
            Assert.assertEquals(List.of("((x 7))"), responses(r));
        }
    }

    /** Commands already built run as parsed ones do; an empty list runs nothing */
    @Test
    public void builtCommandsContinueTheRun() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            h.run("(set-logic QF_UF)(declare-fun p () Bool)", null, false, null);
            IExpr.IFactory f = session.exprs();
            ICommand.IFactory cf = session.commands();
            RunResult r = h.run(List.of(cf.assertCommand(f.symbol("p")), cf.check_sat()), true, null);
            Assert.assertEquals(0, r.exitCode());
            Assert.assertTrue(responses(r).toString(), responses(r).contains("unknown"));
            r = h.run(List.of(), true, null);
            Assert.assertEquals(0, r.exitCode());
            Assert.assertEquals(List.of(), r.executed());
        }
    }

    /** An illegal built command is an error with exit code 1, and the handle goes on */
    @Test
    public void anIllegalCommandIsReported() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            h.run("(set-logic QF_UF)", null, false, null);
            IExpr.IFactory f = session.exprs();
            ICommand.IFactory cf = session.commands();
            RunResult r = h.run(List.of(cf.pop(f.numeral(5))), true, null);
            Assert.assertEquals(1, r.exitCode());
            Assert.assertTrue(errors(r), errors(r).contains("The argument to a pop command is too large: 5"));
            r = h.run(List.of(cf.assertCommand(f.symbol("q"))), true, null);
            Assert.assertTrue(errors(r), errors(r).contains("Unknown constant symbol q"));
            java.util.ArrayList<ICommand> withNull = new java.util.ArrayList<>();
            withNull.add(null);
            try {
                h.run(withNull, true, null);
                Assert.fail("ran a null command");
            } catch (IllegalArgumentException e) {
                // reported to the caller
            }
            Assert.assertEquals(0, h.run(List.of(cf.check_sat()), true, null).exitCode());
        }
    }

    /** An exit ends the solver; a later run is an error */
    @Test
    public void anExitEndsTheSolver() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            Assert.assertEquals(0, h.run("(set-logic QF_UF)(exit)", null, true, null).exitCode());
            Assert.assertEquals(SolverHandle.State.EXITED, h.state());
            RunResult r = h.run("(check-sat)", null, true, null);
            Assert.assertEquals(1, r.exitCode());
            Assert.assertTrue(errors(r), errors(r).contains("the solver has ended"));
        }
    }

    /** A follow-up run halts at its first error (parse error, solver error, built commands); the solver goes on */
    @Test
    public void aRunHaltsAtItsFirstError() throws Exception {
        try (SolverHandle h = session.newSolver("test")) {
            h.run("(set-logic QF_UF)(declare-fun p () Bool)", null, false, null);
            RunResult r = h.run("(assert p))(check-sat)", null, true, null);
            Assert.assertEquals(1, r.exitCode());
            Assert.assertFalse(responses(r).toString(), responses(r).contains("unknown"));
            r = h.run("(assert q)(check-sat)", null, true, null);
            Assert.assertEquals(1, r.exitCode());
            Assert.assertFalse(responses(r).toString(), responses(r).contains("unknown"));
            ICommand.IFactory cf = session.commands();
            r = h.run(List.of(cf.assertCommand(session.exprs().symbol("q")), cf.check_sat()), true, null);
            Assert.assertFalse(responses(r).toString(), responses(r).contains("unknown"));
            r = h.run(List.of(cf.check_sat()), true, null);
            Assert.assertEquals(List.of("unknown"), responses(r));
        }
    }

    /** With a real solver, an error the solver returns halts the run, and the solver goes on */
    @Test
    public void aRealSolverErrorHaltsTheRun() throws Exception {
        Assume.assumeTrue("z3-4.16.0 not present", z3Present());
        try (SolverHandle h = session.newSolver("z3-4.16.0")) {
            h.run("(set-logic QF_LIA)(declare-fun x () Int)", null, false, null);
            // z3 rejects get-unsat-core: :produce-unsat-cores is not set
            RunResult r = h.run("(check-sat)(get-unsat-core)(assert (> x 0))(check-sat)", null, true, null);
            Assert.assertEquals(1, r.exitCode());
            Assert.assertEquals(List.of("sat"), responses(r));
            Assert.assertTrue(errors(r), errors(r).contains("unsat core construction is not enabled"));
            Assert.assertEquals(List.of("sat"), responses(h.run("(check-sat)", null, true, null)));
        }
    }

    /** A run that stops at an error logs why, whether or not --abort is set */
    @Test
    public void aStopIsExplained() throws Exception {
        List<String> diags = new java.util.ArrayList<>();
        org.smtlib.Log.IListener l = new org.smtlib.Log.IListener() {
            @Override public void logOut(String msg) {}
            @Override public void logOutNoln(String msg) {}
            @Override public void logOut(IResponse result) {}
            @Override public void logError(String msg) {}
            @Override public void logError(IResponse.IError result) {}
            @Override public void logDiag(String msg) { diags.add(msg); }
            @Override public void indent(String chars) {}
        };
        try (SolverHandle h = session.newSolver("test", l)) {
            h.run("(set-logic QF_UF)(assert q)(check-sat)", null, true, null);
        }
        Assert.assertTrue(diags.toString(), diags.contains("Aborting because of a type-checking error"));
    }
}
