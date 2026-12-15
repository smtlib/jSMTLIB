package org.smtlib.test.example;

import java.io.ByteArrayOutputStream;
import java.io.PrintStream;
import java.util.List;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;
import org.smtlib.SMT;
import org.smtlib.sexpr.Printer;

/** The User Guide's example of adding a command (C_assert_all, SMTWithAssertAll) works as
 *  the guide says */
public class AssertAllExampleTests {

    private SMT smt;
    private final ByteArrayOutputStream outBuf = new ByteArrayOutputStream();
    private final PrintStream outPs = new PrintStream(outBuf);

    @Before
    public void setUp() {
        smt = SMTWithAssertAll.create();
        smt.smtConfig.log.setChannels(outPs, outPs);
    }

    @After
    public void tearDown() {
        smt.cleanup();
    }

    private String run(String... args) {
        smt.exec(args);
        outPs.flush();
        return outBuf.toString().replace("\r\n", "\n");
    }

    private static final String SCRIPT = "(set-logic QF_LIA)(declare-const x Int)"
            + "(assert-all (> x 0) (< x 3))(check-sat)";

    /** The command asserts its expressions, with or without --relax */
    @Test
    public void assertsEachExpression() {
        Assert.assertEquals("success\nsuccess\nsuccess\nunknown\n", run("--solver", "test", "--text", SCRIPT));
    }

    @Test
    public void worksUnderRelax() {
        Assert.assertEquals("success\nsuccess\nsuccess\nunknown\n", run("--relax", "--solver", "test", "--text", SCRIPT));
    }

    /** It stops at, and answers with, the first expression the solver does not accept */
    @Test
    public void answersTheFirstError() {
        String out = run("--noshow", "--solver", "test", "--text", "(set-option :produce-assertions true)"
                + "(set-logic QF_LIA)(declare-const x Int)(assert-all (> x 0) (> y 0) (< x 3))(get-assertions)");
        Assert.assertEquals("success\nsuccess\nsuccess\n(error \"Unknown constant symbol y\")\n(\n(> x 0)\n)\n", out);
    }

    /** A parse error in an argument is reported, and the command is not executed */
    @Test
    public void reportsAParseError() {
        String out = run("--noshow", "--solver", "test", "--text", "(set-logic QF_LIA)(assert-all (> 1 0) ())(check-sat)");
        Assert.assertEquals("success\n(error \"Expected an identifier or reserved word here, not a )\")\nunknown\n", out);
    }

    /** It prints as it was written */
    @Test
    public void printsItself() throws Exception {
        C_assert_all c = new C_assert_all(List.of(smt.smtConfig.exprFactory.symbol("p"),
                smt.smtConfig.exprFactory.symbol("q")));
        Assert.assertEquals("(assert-all p q)", Printer.write(smt.smtConfig, c));
    }
}
