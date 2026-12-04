package org.smtlib.test;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.ICommand;
import org.smtlib.IParser;
import org.smtlib.IResponse;
import org.smtlib.SMT;
import org.smtlib.solvers.Solver_test;

/** Whether a failed command defines its :named labels is one setting,
 *  SMT.Configuration.failedCommandDefinesLabels (#246); the .tst tests in tests/named cover the
 *  default (false). This checks both values, for assert, define-fun and define-funs-rec. */
public class FailedCommandLabelsApiTests {

    private static final String SCRIPT =
            "(set-logic ALL)(declare-fun y () Bool)"
            + "(assert (and (! (not y) :named a) misspelled))"
            + "(define-fun bad () Int (! (not y) :named b))"
            + "(define-funs-rec ((m1 ((n Bool)) Bool) (m2 ((n Bool)) Bool)) ((! y :named c) (! (and n y) :named d)))";

    /** Runs SCRIPT, then reports for each of a, b, c, m1 whether it is defined (an assert of it succeeds) */
    private static String defined(boolean failedCommandDefinesLabels) throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        config.failedCommandDefinesLabels = failedCommandDefinesLabels;
        Solver_test solver = new Solver_test(config, "test");
        Assert.assertTrue(solver.start().isOK());
        IParser p = config.smtFactory.createParser(config, config.smtFactory.createSource(SCRIPT, null));
        int errors = 0;
        ICommand cmd;
        while ((cmd = p.parseCommand()) != null) {
            if (cmd.execute(solver).isError()) errors++;
        }
        Assert.assertEquals(3, errors);
        StringBuilder sb = new StringBuilder();
        for (String name: new String[]{"a", "b", "c", "(m1 true)"}) {
            IParser q = config.smtFactory.createParser(config,
                    config.smtFactory.createSource("(assert " + name + ")", null));
            IResponse r = q.parseCommand().execute(solver);
            sb.append(r.isOK() ? "+" : "-");
        }
        return sb.toString();
    }

    @Test
    public void failedCommandDefinesNoLabels() throws Exception {
        Assert.assertEquals("----", defined(false));
    }

    @Test
    public void failedCommandKeepsItsLabelsButNotItsFunctions() throws Exception {
        Assert.assertEquals("+++-", defined(true));
    }
}
