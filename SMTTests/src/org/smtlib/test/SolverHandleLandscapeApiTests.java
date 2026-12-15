/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.test;

import java.io.File;
import java.util.ArrayList;
import java.util.List;
import java.util.Properties;
import java.util.concurrent.TimeUnit;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.CheckSatOutcome;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IParser;
import org.smtlib.IPos;
import org.smtlib.IResponse;
import org.smtlib.Log;
import org.smtlib.RunResult;
import org.smtlib.SMT;
import org.smtlib.SmtSession;
import org.smtlib.SolverHandle;
import org.smtlib.SolverInfo;
import org.smtlib.SolverStartException;
import org.smtlib.SolverStartException.Reason;
import org.smtlib.solvers.Solver_test;

/** The landscape of the session API (#177, #260): every command method of a solver handle, on the test solver
 *  and, with --typecheck, on a real solver (a stand-in process) whose commands the type-checking shadow gates,
 *  with a well-sorted and an ill-sorted case of each gated method; the handle's own accessors and its life
 *  cycle; and the ways a start can fail. Each test lists the responses it expects, one per call, in order. */
public class SolverHandleLandscapeApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private static final String JAVA = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";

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

    /** One command parsed from the text */
    @SuppressWarnings("unchecked")
    static <T extends ICommand> T cmd(SmtSession s, String text) throws Exception {
        IParser p = s.parser(text, null);
        ICommand c = p.parseCommand();
        Assert.assertNotNull(text, c);
        Assert.assertFalse(text, p.commandHasError());
        return (T) c;
    }

    static IExpr expr(SmtSession s, String text) throws Exception {
        IExpr e = s.parser(text, null).parseExpr();
        Assert.assertNotNull(text, e);
        return e;
    }

    static String text(SmtSession s, IResponse r) {
        // the printer ends lines with the platform's line separator
        return s.printer().toString(r).replace("\r\n", "\n");
    }

    /** A session whose solver "flat" is a stand-in process answering success to every command and sat to
     *  check-sat (FlatAnswerProcess), opened with the given arguments */
    static SmtSession flatSession(String... args) {
        SmtSession s = SmtSession.open(args);
        Properties p = new Properties();
        p.setProperty("org.smtlib.solver_flat.command",
                JAVA + ",-cp," + System.getProperty("java.class.path") + ",org.smtlib.test.FlatAnswerProcess,sat");
        s.setProperties(p);
        return s;
    }

    /** Compares the responses, one "call: response" line each, with those expected */
    static void assertTrace(List<String> expected, List<String> actual) {
        Assert.assertEquals(String.join("\n", expected), String.join("\n", actual));
    }

    // Every command method, on the test solver

    @Test
    public void everyCommandMethodOnTheTestSolver() throws Exception {
        SmtSession s = session;
        IExpr.IFactory f = s.exprs();
        List<String> t = new ArrayList<>();
        try (SolverHandle h = s.newSolver("test")) {
            t.add("set_info: " + text(s, h.set_info(f.keyword(":smt-lib-version"), f.decimal("2.7"))));
            for (String option : new String[] { ":produce-models", ":produce-unsat-cores", ":produce-unsat-assumptions",
                    ":produce-assignments", ":produce-assertions", ":produce-proofs" }) {
                t.add("set_option " + option + ": " + text(s, h.set_option(f.keyword(option), f.symbol("true"))));
            }
            t.add("get_option: " + text(s, h.get_option(f.keyword(":produce-models"))));
            t.add("get_info: " + text(s, h.get_info(f.keyword(":name"))));
            t.add("echo: " + text(s, h.echo(f.unquotedString("hello"))));
            h.comment("; a comment");
            t.add("set_logic: " + text(s, h.set_logic(null, "ALL")));
            t.add("declare_sort: " + text(s, h.declare_sort(cmd(s, "(declare-sort U 0)"))));
            t.add("declare_sort_parameter: " + text(s, h.declare_sort_parameter(cmd(s, "(declare-sort-parameter P)"))));
            t.add("define_sort: " + text(s, h.define_sort(cmd(s, "(define-sort Pair (X) (Array X X))"))));
            t.add("declare_const: " + text(s, h.declare_const(cmd(s, "(declare-const u U)"))));
            t.add("declare_fun: " + text(s, h.declare_fun(cmd(s, "(declare-fun g (Int) Int)"))));
            t.add("define_const: " + text(s, h.define_const(cmd(s, "(define-const k Int 3)"))));
            t.add("define_fun: " + text(s, h.define_fun(cmd(s, "(define-fun inc ((n Int)) Int (+ n 1))"))));
            t.add("define_fun_rec: " + text(s, h.define_fun_rec(cmd(s,
                    "(define-fun-rec fact ((n Int)) Int (ite (<= n 0) 1 (* n (fact (- n 1)))))"))));
            t.add("define_funs_rec: " + text(s, h.define_funs_rec(cmd(s, "(define-funs-rec ((ev ((n Int)) Bool) "
                    + "(od ((n Int)) Bool)) ((ite (= n 0) true (od (- n 1))) (ite (= n 0) false (ev (- n 1)))))"))));
            t.add("declare_datatype: " + text(s, h.declare_datatype(cmd(s, "(declare-datatype Color ((red) (green)))"))));
            t.add("declare_datatypes: " + text(s, h.declare_datatypes(cmd(s,
                    "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))"))));
            t.add("push: " + text(s, h.push(1)));
            t.add("assertExpr: " + text(s, h.assertExpr(expr(s, "(! (> (g k) 0) :named a1)"))));
            Assert.assertNull("no check-sat yet", h.lastCheckSat());
            t.add("check_sat: " + text(s, h.check_sat()));
            t.add("lastCheckSat: " + h.lastCheckSat());
            t.add("get_assertions: " + text(s, h.get_assertions()));
            t.add("get_model: " + text(s, h.get_model()));
            t.add("get_value: " + text(s, h.get_value(expr(s, "(g k)"), expr(s, "k"))));
            t.add("get_assignment: " + text(s, h.get_assignment()));
            t.add("get_proof: " + text(s, h.get_proof()));
            t.add("get_unsat_core: " + text(s, h.get_unsat_core()));
            t.add("check_sat_assuming: " + text(s, h.check_sat_assuming(expr(s, "(< (g k) 0)"))));
            t.add("get_unsat_assumptions: " + text(s, h.get_unsat_assumptions()));
            t.add("pop: " + text(s, h.pop(1)));
            t.add("lastCheckSat after pop: " + h.lastCheckSat());
            t.add("reset_assertions: " + text(s, h.reset_assertions()));
            t.add("reset: " + text(s, h.reset()));
        }
        assertTrace(List.of(
                "set_info: success",
                "set_option :produce-models: success",
                "set_option :produce-unsat-cores: success",
                "set_option :produce-unsat-assumptions: success",
                "set_option :produce-assignments: success",
                "set_option :produce-assertions: success",
                "set_option :produce-proofs: success",
                "get_option: true",
                "get_info: (:name \"test\")",
                "echo: \"hello\"",
                "set_logic: success",
                "declare_sort: success",
                "declare_sort_parameter: success",
                "define_sort: success",
                "declare_const: success",
                "declare_fun: success",
                "define_const: success",
                "define_fun: success",
                "define_fun_rec: success",
                "define_funs_rec: success",
                "declare_datatype: success",
                "declare_datatypes: success",
                "push: success",
                "assertExpr: success",
                "check_sat: unknown",
                "lastCheckSat: UNKNOWN",
                "get_assertions: (\n(! (> (g k) 0) :named a1)\n)",
                "get_model: unsupported",
                "get_value: unsupported",
                "get_assignment: unsupported",
                "get_proof: (error \"The get-proof command is only valid immediately after check-sat returned unsat\")",
                "get_unsat_core: (error \"The get-unsat-core command is only valid immediately after check-sat returned unsat\")",
                "check_sat_assuming: unknown",
                "get_unsat_assumptions: (error \"The get-unsat-assumptions command is only valid immediately after "
                        + "check-sat-assuming returned unsat\")",
                "pop: success",
                "lastCheckSat after pop: null",
                "reset_assertions: success",
                "reset: success"), t);
    }

    // Every command method, on a real solver with --typecheck

    @Test
    public void typecheckShadowGatesEveryCommandMethod() throws Exception {
        try (SmtSession s = flatSession("--typecheck", "--set-option", ":global-declarations false")) {
            IExpr.IFactory f = s.exprs();
            List<String> t = new ArrayList<>();
            try (SolverHandle h = s.newSolver("flat")) {
                t.add("set_logic bad: " + text(s, h.set_logic(null, "NOSUCHLOGIC")));
                t.add("set_logic: " + text(s, h.set_logic(null, "ALL")));
                t.add("declare_sort: " + text(s, h.declare_sort(cmd(s, "(declare-sort U 0)"))));
                t.add("declare_sort again: " + text(s, h.declare_sort(cmd(s, "(declare-sort U 0)"))));
                t.add("declare_sort_parameter: " + text(s, h.declare_sort_parameter(cmd(s, "(declare-sort-parameter P)"))));
                t.add("declare_sort_parameter again: " + text(s, h.declare_sort_parameter(cmd(s, "(declare-sort-parameter P)"))));
                t.add("define_sort bad: " + text(s, h.define_sort(cmd(s, "(define-sort S () Q)"))));
                t.add("define_sort: " + text(s, h.define_sort(cmd(s, "(define-sort S () Int)"))));
                t.add("declare_const bad: " + text(s, h.declare_const(cmd(s, "(declare-const z Q)"))));
                t.add("declare_const: " + text(s, h.declare_const(cmd(s, "(declare-const z S)"))));
                t.add("declare_fun bad: " + text(s, h.declare_fun(cmd(s, "(declare-fun g (Q) Int)"))));
                t.add("declare_fun: " + text(s, h.declare_fun(cmd(s, "(declare-fun g (Int) Int)"))));
                t.add("define_const bad: " + text(s, h.define_const(cmd(s, "(define-const k Int true)"))));
                t.add("define_const: " + text(s, h.define_const(cmd(s, "(define-const k Int 3)"))));
                t.add("define_fun bad: " + text(s, h.define_fun(cmd(s, "(define-fun inc ((n Int)) Int (not n))"))));
                t.add("define_fun: " + text(s, h.define_fun(cmd(s, "(define-fun inc ((n Int)) Int (+ n 1))"))));
                t.add("define_fun_rec bad: " + text(s, h.define_fun_rec(cmd(s, "(define-fun-rec r ((n Int)) Int (r true))"))));
                t.add("define_fun_rec: " + text(s, h.define_fun_rec(cmd(s, "(define-fun-rec r ((n Int)) Int (r n))"))));
                t.add("define_funs_rec bad: " + text(s, h.define_funs_rec(cmd(s, "(define-funs-rec ((ev ((n Int)) Bool)) ((od n)))"))));
                t.add("define_funs_rec: " + text(s, h.define_funs_rec(cmd(s, "(define-funs-rec ((ev ((n Int)) Bool)) ((ev n)))"))));
                t.add("declare_datatype bad: " + text(s, h.declare_datatype(cmd(s, "(declare-datatype C ((c (fld Q))))"))));
                t.add("declare_datatype: " + text(s, h.declare_datatype(cmd(s, "(declare-datatype C ((c (fld Int))))"))));
                t.add("declare_datatypes bad: " + text(s, h.declare_datatypes(cmd(s,
                        "(declare-datatypes ((L 0)) (((nil) (cons (hd Q) (tl L)))))"))));
                t.add("declare_datatypes: " + text(s, h.declare_datatypes(cmd(s,
                        "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))"))));
                t.add("push: " + text(s, h.push(1)));
                t.add("declare_fun in scope: " + text(s, h.declare_fun(cmd(s, "(declare-fun scoped (Int) Int)"))));
                t.add("assertExpr bad: " + text(s, h.assertExpr(expr(s, "(g k)"))));
                t.add("assertExpr: " + text(s, h.assertExpr(expr(s, "(and (> (g k) (inc z)) (= (r 1) 1) (ev 2) (= (fld (c 1)) 1))"))));
                t.add("check_sat: " + text(s, h.check_sat()));
                t.add("check_sat_assuming bad: " + text(s, h.check_sat_assuming(expr(s, "(g k)"))));
                t.add("check_sat_assuming: " + text(s, h.check_sat_assuming(expr(s, "(> k 0)"))));
                t.add("get_value bad: " + text(s, h.get_value(expr(s, "(g true)"))));
                // passed by the shadow; the stand-in answers get-value with an empty line
                t.add("get_value is an error: " + h.get_value(expr(s, "(g k)")).isError());
                t.add("pop bad: " + text(s, h.pop(5)));
                t.add("pop: " + text(s, h.pop(1)));
                // the shadow popped the scope too: scoped is gone, g (declared before the push) is not
                t.add("assertExpr popped: " + text(s, h.assertExpr(expr(s, "(> (scoped 1) 0)"))));
                t.add("assertExpr global: " + text(s, h.assertExpr(expr(s, "(> k 0)"))));
                // :global-declarations reaches the shadow through set_option too
                t.add("set_option global: " + text(s, h.set_option(f.keyword(":global-declarations"), f.symbol("true"))));
                t.add("reset_assertions: " + text(s, h.reset_assertions()));
                t.add("reset: " + text(s, h.reset()));
                t.add("set_logic after reset: " + text(s, h.set_logic(null, "ALL")));
                t.add("execute set-option global: " + text(s, h.execute((ICommand) cmd(s, "(set-option :global-declarations false)"))));
                t.add("execute unchecked: " + text(s, h.execute((ICommand) cmd(s, "(echo \"e\")"))));
                t.add("execute undeclared: " + text(s, h.execute((ICommand) cmd(s, "(assert (= (nosuchfn 1) 1))"))));
                t.add("execute bad define-fun-rec: " + text(s, h.execute((ICommand) cmd(s,
                        "(define-fun-rec r3 ((n Int)) Int (r3 true))"))));
                // a script, through execute(IScript): the shadow checks each of its commands; it stops at a refusal
                t.add("script: " + text(s, h.execute(s.parseScript("(declare-fun q () Int)(assert (> q 0))(assert q)(check-sat)", null))));
                t.add("script with define-fun-rec: " + text(s, h.execute(s.parseScript(
                        "(define-fun-rec rs ((n Int)) Int (rs n))(assert (= (rs 1) 1))", null))));
                RunResult r = h.run("(define-fun-rec rr ((n Int)) Int (rr n))(assert (= (rr 1) 1))(assert (rr 1))", null, false, null);
                t.add("run: " + r.executed().stream().map(e -> text(s, e.response())).toList());
            }
            assertTrace(List.of(
                    "set_logic bad: (error \"No logic file found for NOSUCHLOGIC\")",
                    "set_logic: success",
                    "declare_sort: success",
                    "declare_sort again: (error \"The identifier is already declared to be a sort: U\")",
                    "declare_sort_parameter: success",
                    "declare_sort_parameter again: (error \"The identifier is already declared to be a sort: P\")",
                    "define_sort bad: (error \"No such sort symbol declared: Q\")",
                    "define_sort: success",
                    "declare_const bad: (error \"No such sort symbol declared: Q\")",
                    "declare_const: success",
                    "declare_fun bad: (error \"No such sort symbol declared: Q\")",
                    "declare_fun: success",
                    "define_const bad: (error \"Declared sort of the result does not match the sort of the expression: Int vs. Bool\")",
                    "define_const: success",
                    "define_fun bad: (error \"Argument 1 of not has sort Int, expected Bool\")",
                    "define_fun: success",
                    "define_fun_rec bad: (error \"Argument 1 of r has sort Bool, expected Int\")",
                    "define_fun_rec: success",
                    "define_funs_rec bad: (error \"Unknown predicate symbol od with argument types Int\")",
                    "define_funs_rec: success",
                    "declare_datatype bad: (error \"No such sort symbol declared: Q\")",
                    "declare_datatype: success",
                    "declare_datatypes bad: (error \"No such sort symbol declared: Q\")",
                    "declare_datatypes: success",
                    "push: success",
                    "declare_fun in scope: success",
                    "assertExpr bad: (error \"Expected an expression with Bool sort, not Int\")",
                    "assertExpr: success",
                    "check_sat: sat",
                    "check_sat_assuming bad: (error \"Expected an expression with Bool sort, not Int\")",
                    "check_sat_assuming: sat",
                    "get_value bad: (error \"Argument 1 of g has sort Bool, expected Int\")",
                    "get_value is an error: true",
                    "pop bad: (error \"The argument to a pop command is too large: 5 vs. a maximum of 1\")",
                    "pop: success",
                    "assertExpr popped: (error \"Unknown predicate symbol scoped with argument types Int\")",
                    "assertExpr global: success",
                    "set_option global: success",
                    "reset_assertions: success",
                    "reset: success",
                    "set_logic after reset: success",
                    "execute set-option global: success",
                    "execute unchecked: success",
                    "execute undeclared: (error \"Unknown predicate symbol nosuchfn with argument types Int\")",
                    "execute bad define-fun-rec: (error \"Argument 1 of r3 has sort Bool, expected Int\")",
                    "script: (error \"Expected an expression with Bool sort, not Int\")",
                    "script with define-fun-rec: success",
                    "run: [success, success, (error \"Expected an expression with Bool sort, not Int\")]"), t);
        }
    }

    // The handle itself

    @Test
    public void handleAccessorsAndLifeCycle() throws Exception {
        SmtSession s = session;
        SolverHandle h = s.newSolver("test");
        Assert.assertSame(s, h.session());
        Assert.assertEquals("test", h.info().name());
        Assert.assertEquals(SolverHandle.State.READY, h.state());
        Assert.assertTrue(h.isAlive());
        Assert.assertEquals(List.of(h), s.handles());
        // a script with no exit leaves the handle running
        IResponse r = h.execute(s.parseScript("(set-logic QF_LIA)(declare-const a Int)(assert (> a 0))(check-sat)", null));
        Assert.assertEquals(CheckSatOutcome.UNKNOWN, h.outcomeOf(r));
        Assert.assertEquals(CheckSatOutcome.UNKNOWN, h.lastCheckSat());
        Assert.assertEquals(CheckSatOutcome.SAT, h.outcomeOf(s.responses().sat()));
        Assert.assertEquals(CheckSatOutcome.ERROR, h.outcomeOf(s.responses().error("x")));
        Assert.assertEquals(SolverHandle.State.READY, h.state());
        // a script that exits ends it
        h.execute(s.parseScript("(check-sat)(exit)", null));
        Assert.assertEquals(SolverHandle.State.EXITED, h.state());
        Assert.assertFalse(h.isAlive());
        Assert.assertEquals(List.of(), s.handles());
        for (IResponse after : new IResponse[] { h.check_sat(), h.reset_assertions(), h.get_info(s.exprs().keyword(":name")) }) {
            Assert.assertEquals("(error \"the solver has ended\")", text(s, after));
        }
        h.comment("; ignored after the exit");
        h.close();
        Assert.assertEquals(SolverHandle.State.EXITED, h.state());

        // a cancelled handle answers every command with an error
        SolverHandle c = s.newSolver("test");
        c.cancel();
        Assert.assertEquals(SolverHandle.State.CANCELLED, c.state());
        Assert.assertEquals(CheckSatOutcome.CANCELLED, c.outcomeOf(s.responses().sat()));
        for (IResponse after : new IResponse[] { c.check_sat(), c.declare_fun(cmd(s, "(declare-fun x () Int)")) }) {
            Assert.assertEquals("(error \"the solver was cancelled\")", text(s, after));
        }
        c.close();
    }

    // The session

    /** A listener recording what it is told */
    static final class Recorder implements Log.IListener {
        final List<String> calls = new ArrayList<>();
        @Override public void logOut(String msg) { calls.add("out " + msg); }
        @Override public void logOutNoln(String msg) { calls.add("outNoln " + msg); }
        @Override public void logOut(IResponse result) { calls.add("outResponse"); }
        @Override public void logError(String msg) { calls.add("error " + msg); }
        @Override public void logError(IResponse.IError result) { calls.add("errorResponse " + result.errorMsg()); }
        @Override public void logDiag(String msg) { calls.add("diag " + msg); }
        @Override public void logWarning(IPos pos, String msg) { calls.add("warning " + msg); }
        @Override public void indent(String chars) { calls.add("indent"); }
    }

    @Test
    public void sessionListenersAndFactories() throws Exception {
        Recorder rec = new Recorder();
        try (SmtSession s = SmtSession.open("--verbose", "2")) {
            s.addListener(rec);
            Assert.assertNotNull(s.sorts().createSortExpression(s.exprs().symbol("Int")));
            Assert.assertTrue(s.responses().error("e").isError());
            try (SolverHandle h = s.newSolver("test")) {
                h.run("(set-logic QF_LIA)(echo \"x\")(declare-const a Int)(assert (> a 0.5))(check-sat)", "t.smt2", false, null);
            }
            Assert.assertEquals("diag #start test", rec.calls.get(0));
            Assert.assertTrue(rec.calls.toString(), rec.calls.contains("diag #Command to execute: (echo \"x\")"));
            int n = rec.calls.size();
            s.removeListener(rec);
            try (SolverHandle h = s.newSolver("test")) {
                h.run("(assert (> b 0))", null, false, null);
            }
            Assert.assertEquals("a removed listener is told nothing", n, rec.calls.size());
        }
    }

    // The ways a start fails

    /** An adapter whose start fails */
    public static class FailingStart extends Solver_test {
        public FailingStart(SMT.Configuration config, String exec) { super(config, exec); }
        @Override public IResponse start() { return smtConfig.responseFactory.error("no start today"); }
    }

    /** An adapter whose start throws */
    public static class ThrowingStart extends Solver_test {
        public ThrowingStart(SMT.Configuration config, String exec) { super(config, exec); }
        @Override public IResponse start() { throw new IllegalStateException("start blew up"); }
    }

    /** An adapter whose constructor throws */
    public static class ThrowingConstructor extends Solver_test {
        public ThrowingConstructor(SMT.Configuration config, String exec) {
            super(config, exec);
            throw new IllegalStateException("constructor blew up");
        }
    }

    private SolverStartException startFailure(String adapter) {
        try {
            session.newSolver("stand-1.0", "--exec", JAVA, "--adapter", adapter).close();
            throw new AssertionError("started with " + adapter);
        } catch (SolverStartException e) {
            return e;
        }
    }

    @Test
    public void startFailuresGiveTheirReasons() throws Exception {
        String me = SolverHandleLandscapeApiTests.class.getName();
        SolverStartException e = startFailure(me + "$FailingStart");
        Assert.assertEquals(Reason.FAILED_TO_START, e.reason());
        Assert.assertEquals("stand-1.0 failed to start: no start today", e.getMessage());
        e = startFailure(me + "$ThrowingStart");
        Assert.assertEquals(Reason.FAILED_TO_START, e.reason());
        Assert.assertEquals("stand-1.0 failed to start: start blew up", e.getMessage());
        e = startFailure(me + "$ThrowingConstructor");
        Assert.assertEquals(Reason.ADAPTER_MISSING, e.reason());
        Assert.assertTrue(e.getMessage(), e.getMessage().startsWith("The constructor of " + me + "$ThrowingConstructor failed: "));
        e = startFailure("java.lang.Object");
        Assert.assertEquals(Reason.ADAPTER_MISSING, e.reason());
        Assert.assertTrue(e.getMessage(), e.getMessage().startsWith("Could not construct the adapter java.lang.Object: "));
        Assert.assertEquals(List.of(), session.handles());
    }

    /** A .command with no %exec%: the executable takes the place of its first word; else its first word must exist */
    @Test
    public void commandsAndTheirLaunchers() throws Exception {
        Properties p = new Properties();
        p.setProperty("org.smtlib.solver_cmd.command", "whatever,-q");
        p.setProperty("org.smtlib.solver_cmd.exec", JAVA);
        p.setProperty("org.smtlib.solver_lnc.command", "no-such-launcher-here,%exec%");
        p.setProperty("org.smtlib.solver_lnc.exec", JAVA);
        session.setProperties(p);
        SolverInfo i = session.describe("cmd");
        Assert.assertEquals(List.of(JAVA, "-q"), i.command());
        Assert.assertNull(i.whyNot(), i.problem());
        i = session.describe("lnc");
        Assert.assertEquals(Reason.NOT_FOUND, i.problem());
        Assert.assertEquals("the launcher of lnc is not found: no-such-launcher-here", i.whyNot());
    }
}
