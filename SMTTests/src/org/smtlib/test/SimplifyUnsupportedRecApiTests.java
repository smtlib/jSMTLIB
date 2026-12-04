package org.smtlib.test;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.ICommand;
import org.smtlib.IParser;
import org.smtlib.IResponse;
import org.smtlib.SMT;
import org.smtlib.solvers.Solver_simplify;

/** Simplify answers define-fun-rec and define-funs-rec with unsupported; the adapter still type-checks
 *  them, but must leave its symbol table unchanged, so the names (and any :named labels in the bodies)
 *  stay free to declare (#247). */
public class SimplifyUnsupportedRecApiTests {

    private static String run(String script) throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        Solver_simplify solver = new Solver_simplify(config, "simplify") {
            { solverProcess = new NegativePushPopApiTests.FakeSolverProcess(); }
        };
        IParser p = config.smtFactory.createParser(config, config.smtFactory.createSource(script, null));
        StringBuilder sb = new StringBuilder();
        ICommand cmd;
        while ((cmd = p.parseCommand()) != null) {
            IResponse r = cmd.execute(solver);
            sb.append(config.defaultPrinter.toString(r)).append('\n');
        }
        return sb.toString();
    }

    @Test
    public void unsupportedDefineFunRecDefinesNothing() throws Exception {
        Assert.assertEquals("success\nunsupported\nsuccess\nsuccess\n",
                run("(set-logic ALL)(define-fun-rec g ((n Bool)) Bool (! (not true) :named p))"
                        + "(declare-fun g (Bool) Bool)(declare-fun p () Bool)"));
    }

    @Test
    public void unsupportedDefineFunsRecDefinesNothing() throws Exception {
        Assert.assertEquals("success\nunsupported\nsuccess\nsuccess\n",
                run("(set-logic ALL)(define-funs-rec ((h1 ((n Bool)) Bool) (h2 ((n Bool)) Bool)) (n (h1 n)))"
                        + "(declare-fun h1 (Bool) Bool)(declare-fun h2 (Bool) Bool)"));
    }

    @Test
    public void malformedDefineFunRecIsStillReported() throws Exception {
        Assert.assertEquals("success\n(error \"No such sort symbol declared: U\")\n",
                run("(set-logic ALL)(define-fun-rec g ((n U)) Bool true)"));
    }
}
