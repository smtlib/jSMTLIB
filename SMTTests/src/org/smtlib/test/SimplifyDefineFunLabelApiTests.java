package org.smtlib.test;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.ICommand;
import org.smtlib.IParser;
import org.smtlib.SMT;
import org.smtlib.solvers.Solver_simplify;

/** The Simplify adapter defines a define-fun or define-const by an axiom built from the body; checking
 *  that axiom must not define the body's :named labels a second time (#244). A stand-in process
 *  replaces Simplify, so only the adapter's own answers are checked. */
public class SimplifyDefineFunLabelApiTests {

    private static String run(String script) throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        Solver_simplify solver = new Solver_simplify(config, "simplify") {
            { solverProcess = new NegativePushPopApiTests.FakeSolverProcess(); }
        };
        IParser p = config.smtFactory.createParser(config, config.smtFactory.createSource(script, null));
        StringBuilder sb = new StringBuilder();
        ICommand cmd;
        while ((cmd = p.parseCommand()) != null) {
            sb.append(config.defaultPrinter.toString(cmd.execute(solver))).append('\n');
        }
        return sb.toString();
    }

    @Test
    public void labelInDefineFunIsDefinedOnce() throws Exception {
        Assert.assertEquals("success\nsuccess\nsuccess\n(error \"Symbol p is already defined\")\n",
                run("(set-logic ALL)(declare-fun y () Bool)(define-fun c () Bool (! (not y) :named p))"
                        + "(declare-fun p () Bool)"));
    }

    @Test
    public void labelInParameterizedDefineFunIsDefinedOnce() throws Exception {
        Assert.assertEquals("success\nsuccess\nsuccess\n(error \"Symbol p is already defined\")\n",
                run("(set-logic ALL)(declare-fun y () Bool)(define-fun f ((x Bool)) Bool (and x (! (not y) :named p)))"
                        + "(declare-fun p () Bool)"));
    }

    @Test
    public void labelInDefineConstIsDefinedOnce() throws Exception {
        Assert.assertEquals("success\nsuccess\nsuccess\n(error \"Symbol p is already defined\")\n",
                run("(set-logic ALL)(declare-fun y () Bool)(define-const k Bool (! (not y) :named p))(declare-fun p () Bool)"));
    }
}
