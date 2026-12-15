package org.smtlib.test;

import java.util.List;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.SMT;
import org.smtlib.Utils;
import org.smtlib.solvers.Solver_bitwuzla;
import org.smtlib.solvers.Solver_cvc5;
import org.smtlib.solvers.Solver_simplify;
import org.smtlib.solvers.Solver_test;
import org.smtlib.solvers.Solver_yices2;
import org.smtlib.solvers.Solver_z3_4_3;
import org.smtlib.test.NegativePushPopApiTests.FakeSolverProcess;

/** get-value needs at least one term (#174): an empty get-value is not constructible, and
 *  ISolver.get_value() with no terms is answered with an error response, without sending it. */
public class EmptyGetValueApiTests {

    static final String NO_TERMS = "A get-value command must have at least one term";

    @Test
    public void notConstructible() {
        SMT.Configuration config = new SMT.Configuration();
        IllegalArgumentException e = Assert.assertThrows(IllegalArgumentException.class,
                () -> config.commandFactory.get_value(List.of()));
        Assert.assertEquals(NO_TERMS, e.getMessage());
    }

    /** After a check with models on; the missing terms are reported before any state error */
    private static void check(SMT.Configuration config, ISolver solver, FakeSolverProcess fake) {
        Assert.assertTrue(solver.set_option(config.exprFactory.keyword(Utils.PRODUCE_MODELS), Utils.TRUE).isOK());
        Assert.assertTrue(solver.set_logic(null, "QF_UF").isOK());
        if (fake != null) fake.reply = "sat\n";
        solver.check_sat();
        IResponse r = solver.get_value();
        Assert.assertTrue(r.toString(), r.isError());
        Assert.assertEquals(NO_TERMS, ((IResponse.IError) r).errorMsg());
        if (fake != null) for (String c : fake.sent) Assert.assertFalse(c, c.startsWith("(get-value"));
    }

    @Test
    public void testSolver() {
        SMT.Configuration config = new SMT.Configuration();
        Solver_test solver = new Solver_test(config, "test");
        Assert.assertTrue(solver.start().isOK());
        check(config, solver, null);
    }

    /** cvc5 stands for the adapters whose get_value ends in AbstractSolver's */
    @Test
    public void cvc5() {
        SMT.Configuration config = new SMT.Configuration();
        FakeSolverProcess fake = new FakeSolverProcess();
        check(config, new Solver_cvc5(config, "cvc5") { { solverProcess = fake; } }, fake);
    }

    @Test
    public void yices2() {
        SMT.Configuration config = new SMT.Configuration();
        FakeSolverProcess fake = new FakeSolverProcess();
        check(config, new Solver_yices2(config, "yices2") { { solverProcess = fake; } }, fake);
    }

    @Test
    public void bitwuzla() {
        SMT.Configuration config = new SMT.Configuration();
        FakeSolverProcess fake = new FakeSolverProcess();
        check(config, new Solver_bitwuzla(config, "bitwuzla") { { solverProcess = fake; } }, fake);
    }

    @Test
    public void z3_4_3() {
        SMT.Configuration config = new SMT.Configuration();
        FakeSolverProcess fake = new FakeSolverProcess();
        check(config, new Solver_z3_4_3(config, "z3") { { solverProcess = fake; } }, fake);
    }

    /** Simplify has no :produce-models; the missing terms are reported first all the same */
    @Test
    public void simplify() {
        SMT.Configuration config = new SMT.Configuration();
        FakeSolverProcess fake = new FakeSolverProcess();
        ISolver solver = new Solver_simplify(config, "simplify") { { solverProcess = fake; } };
        Assert.assertTrue(solver.set_logic(null, "QF_UF").isOK());
        IResponse r = solver.get_value();
        Assert.assertTrue(r.toString(), r.isError());
        Assert.assertEquals(NO_TERMS, ((IResponse.IError) r).errorMsg());
        Assert.assertTrue(fake.sent.isEmpty());
    }
}
