package org.smtlib.test;

import java.util.List;

import org.junit.Assert;
import org.junit.Test;
import org.junit.function.ThrowingRunnable;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IResponse;
import org.smtlib.SMT;
import org.smtlib.solvers.Solver_test;

/** Values whose illegality their constructor can see, whatever the SMT-LIB version, are not
 *  constructible (#174): standard option and info values of the wrong type, characters no version
 *  allows in a symbol, string literal or keyword, and empty get-value and get-info responses.
 *  ISolver.set_option/set_info, which take the value without a command, answer it with an error. */
public class ValueLegalityApiTests {

    final SMT.Configuration config = new SMT.Configuration();
    final IExpr.IFactory f = config.exprFactory;
    final ICommand.IFactory cf = config.commandFactory;
    final IResponse.IFactory rf = config.responseFactory;

    private static void rejects(String expectedMsg, ThrowingRunnable r) {
        IllegalArgumentException e = Assert.assertThrows(IllegalArgumentException.class, r);
        Assert.assertEquals(expectedMsg, e.getMessage());
    }

    @Test
    public void optionValues() {
        rejects("Expected true or false as the value of :produce-models", () -> cf.set_option(f.keyword(":produce-models"), f.numeral(1)));
        rejects("The value of the option :produce-models may not be null", () -> cf.set_option(f.keyword(":produce-models"), null));
        rejects("Expected true or false as the value of :print-success", () -> cf.set_option(f.keyword(":print-success"), f.numeral(5)));
        rejects("Expected a numeral as the value of :random-seed", () -> cf.set_option(f.keyword(":random-seed"), f.symbol("abc")));
        rejects("Expected a numeral as the value of :verbosity", () -> cf.set_option(f.keyword(":verbosity"), f.unquotedString("x")));
        rejects("Expected a string as the value of :regular-output-channel",
                () -> cf.set_option(f.keyword(":regular-output-channel"), f.numeral(3)));
        // the type is the option's in every version, also where it is not standard
        config.smtlib = SMT.Configuration.SMTLIB.V26;
        rejects("Expected true or false as the value of :expand-definitions",
                () -> cf.set_option(f.keyword(":expand-definitions"), f.numeral(5)));
        // a solver-specific option takes any value, but has one: options are attributes with values (3.9)
        Assert.assertNotNull(cf.set_option(f.keyword(":my-option"), f.numeral(5)));
        rejects("The value of the option :my-option may not be null", () -> cf.set_option(f.keyword(":my-option"), null));
        Assert.assertNotNull(cf.set_option(f.keyword(":produce-models"), f.symbol("true")));
    }

    @Test
    public void infoValues() {
        rejects("The value of :status must be sat, unsat or unknown", () -> cf.set_info(f.keyword(":status"), f.symbol("foo")));
        rejects("The value of :status must be sat, unsat or unknown", () -> cf.set_info(f.keyword(":status"), null));
        rejects("The value of :smt-lib-version must be a decimal", () -> cf.set_info(f.keyword(":smt-lib-version"), f.numeral(2)));
        Assert.assertNotNull(cf.set_info(f.keyword(":status"), f.symbol("sat")));
        Assert.assertNotNull(cf.set_info(f.keyword(":my-info"), null));
    }

    /** ISolver takes an option or info value without building a command, so it checks the value itself */
    @Test
    public void solverChecksValues() {
        Solver_test s = new Solver_test(config, "test");
        Assert.assertTrue(s.start().isOK());
        IResponse r = s.set_option(f.keyword(":produce-models"), f.numeral(1));
        Assert.assertEquals("Expected true or false as the value of :produce-models", ((IResponse.IError) r).errorMsg());
        r = s.set_info(f.keyword(":status"), f.symbol("foo"));
        Assert.assertEquals("The value of :status must be sat, unsat or unknown", ((IResponse.IError) r).errorMsg());
        r = s.set_info(f.keyword(":status"), null);
        Assert.assertEquals("The value of :status must be sat, unsat or unknown", ((IResponse.IError) r).errorMsg());
    }

    /** A null option value is an IllegalArgumentException, as from the command factory, for every kind of
     *  option and both kinds of solver: one checked by jSMTLIB (Solver_test) and an adapter, which checks it
     *  before any use of its process */
    @Test
    public void solverRejectsNullOptionValue() {
        Solver_test s = new Solver_test(config, "test");
        Assert.assertTrue(s.start().isOK());
        org.smtlib.ISolver adapter = new org.smtlib.solvers.Solver_z3_recent(config, "z3");
        for (org.smtlib.ISolver solver : List.of(s, adapter)) {
            for (String option : List.of(":produce-models", ":regular-output-channel", ":diagnostic-output-channel", ":my-option")) {
                rejects("The value of the option " + option + " may not be null", () -> solver.set_option(f.keyword(option), null));
            }
        }
    }

    @Test
    public void characters() {
        rejects("A symbol may not contain the character |: a|b", () -> f.symbol("a|b"));
        rejects("A symbol may not contain the character \\: a\\b", () -> f.symbol("a\\b"));
        rejects("A symbol may not contain the character with code 1", () -> f.symbol("a\u0001b"));
        rejects("A symbol may not contain the character with code 127", () -> f.symbol("|a\u007fb|"));
        rejects("A symbol may not contain the character |: a|b", () -> rf.constant("a|b"));
        rejects("A string literal may not contain the character with code 7", () -> f.unquotedString("a\u0007b"));
        rejects("A string literal may not contain the character with code 7", () -> rf.stringLiteral("a\u0007b"));
        rejects("Not a legal SMT-LIB keyword: \"x\"", () -> f.keyword("x"));
        rejects("Not a legal SMT-LIB keyword: \":\"", () -> f.keyword(":"));
        rejects("Not a legal SMT-LIB keyword: \":a b\"", () -> f.keyword(":a b"));
        rejects("Not a legal SMT-LIB keyword: \":56\"", () -> f.keyword(":56"));
        // white space, bars in pairs, and (version permitting) characters beyond ASCII are legal
        Assert.assertEquals("a b\t", f.symbol("|a b\t|").value());
        Assert.assertEquals("a\tb\n", f.unquotedString("a\tb\n").value());
        Assert.assertEquals("é", f.symbol("é").value());
        Assert.assertEquals(":a.b", f.keyword(":a.b").value());
        // a reserved word depends on the version: the type checker reports it
        Assert.assertEquals("let", f.symbol("let").value());
        Assert.assertEquals(":assert", f.keyword(":assert").value());
    }

    @Test
    public void emptyResponses() {
        rejects("A get-value response must have at least one value", () -> rf.get_value_response(List.of()));
        rejects("A get-info response must have at least one attribute", () -> rf.get_info_response(List.of()));
    }

    /** jSMTLIB's own messages may hold any character; the printer writes one no string may hold as \\u{hex} */
    @Test
    public void errorMessagesPrintLegally() {
        Assert.assertEquals("(error \"a\\u{1}b\\u{7f}c\td\")", config.defaultPrinter.toString(rf.error("a\u0001b\u007fc\td")));
    }
}
