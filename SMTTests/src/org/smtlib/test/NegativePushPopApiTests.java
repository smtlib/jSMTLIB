package org.smtlib.test;

import java.io.IOException;
import java.util.LinkedList;
import java.util.List;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.SMT;
import org.smtlib.SolverProcess;
import org.smtlib.solvers.Solver_cvc5;
import org.smtlib.solvers.Solver_simplify;
import org.smtlib.solvers.Solver_test;
import org.smtlib.solvers.Solver_z3_4_3;

/** A negative push/pop count can only come from the API: SMT-LIB has no negative numerals, so
 *  no INumeral is negative (LiteralLegalityApiTests) and only ISolver.push(int)/pop(int) can
 *  receive one. Every solver answers it with an error response, without sending it to a solver
 *  process (#174; #177 item 6d forwarded it). */
public class NegativePushPopApiTests {

    private static void assertNegativeError(IResponse r) {
        Assert.assertTrue(r.isError());
        Assert.assertEquals("A numeral may not be negative: -1", ((IResponse.IError) r).errorMsg());
    }

    private static void checkLocal(SMT.Configuration config, ISolver solver) {
        Assert.assertTrue(solver.set_logic(null, "QF_UF").isOK());
        assertNegativeError(solver.push(-1));
        assertNegativeError(solver.pop(-1));
    }

    @Test
    public void testSolver() {
        SMT.Configuration config = new SMT.Configuration();
        Solver_test solver = new Solver_test(config, "test");
        Assert.assertTrue(solver.start().isOK());
        checkLocal(config, solver);
        // the stack is unchanged: one pop after one push succeeds, a second does not
        Assert.assertTrue(solver.push(1).isOK());
        Assert.assertTrue(solver.pop(1).isOK());
        Assert.assertTrue(solver.pop(1).isError());
    }

    @Test
    public void simplifySolver() {
        SMT.Configuration config = new SMT.Configuration();
        checkLocal(config, new Solver_simplify(config, "simplify") {
            { solverProcess = new FakeSolverProcess(); }
        });
    }

    @Test
    public void z3_4_3() {
        SMT.Configuration config = new SMT.Configuration();
        FakeSolverProcess fake = new FakeSolverProcess();
        checkProcess(config, fake, new Solver_z3_4_3(config, "z3") {
            { solverProcess = fake; }
        });
    }

    /** cvc5 stands for the adapters whose push/pop are AbstractSolver's */
    @Test
    public void cvc5() {
        SMT.Configuration config = new SMT.Configuration();
        FakeSolverProcess fake = new FakeSolverProcess();
        checkProcess(config, fake, new Solver_cvc5(config, "cvc5") {
            { solverProcess = fake; }
        });
    }

    private static void checkProcess(SMT.Configuration config, FakeSolverProcess fake, ISolver solver) {
        checkLocal(config, solver);
        for (String c : fake.sent) Assert.assertFalse(c, c.startsWith("(push") || c.startsWith("(pop"));
    }

    /** Records each command and answers with the current canned reply, without a real process. */
    static class FakeSolverProcess extends SolverProcess {
        final List<String> sent = new LinkedList<>();
        String reply = "success\n";

        FakeSolverProcess() {
            super(new String[]{"dummy"}, "\n", null);
        }

        @Override
        public String sendAndListen(String... args) throws IOException {
            StringBuilder sb = new StringBuilder();
            for (String a : args) sb.append(a);
            sent.add(sb.toString());
            return reply;
        }
    }
}
