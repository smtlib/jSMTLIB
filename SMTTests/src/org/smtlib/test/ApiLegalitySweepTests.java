package org.smtlib.test;

import java.util.List;
import java.util.function.Supplier;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IExpr.IDeclaration;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.IParser;
import org.smtlib.IResponse;
import org.smtlib.ISort;
import org.smtlib.SMT;
import org.smtlib.impl.SMTExpr;
import org.smtlib.sexpr.ISexpr;
import org.smtlib.sexpr.Sexpr;
import org.smtlib.solvers.Solver_test;

/** The #174 sweep (assessment item 8) of illegal input that only the API can build and that needs
 *  resolution to recognize (sorts, declarations, the configuration): executing it on the test solver
 *  gives an error response, never an exception. Input whose illegality its constructor can see is in
 *  LiteralLegalityApiTests, StructureLegalityApiTests and SymbolLegalityApiTests. */
public class ApiLegalitySweepTests {

    final SMT.Configuration config = new SMT.Configuration();
    final IExpr.IFactory f = config.exprFactory;
    final ICommand.IFactory cf = config.commandFactory;
    final ISort.IFactory sf = config.sortFactory;

    final ISymbol p = f.symbol("p"), q = f.symbol("q"), x = f.symbol("x"), b = f.symbol("b"), c = f.symbol("c");
    final IExpr one = f.numeral(1), two = f.numeral(2);
    final ISort intSort = sf.createSortExpression(f.symbol("Int"));

    static final String DECLS = "(set-logic ALL)(declare-fun f (Int) Int)(declare-const p Bool)(declare-const q Bool)"
            + "(declare-const b (_ BitVec 8))(declare-datatype D ((c) (d (sel Int))))";

    /** Runs the prelude text, then the API-built command, on a fresh test solver; returns the
     *  error message, or "OK" */
    private String run(String prelude, Supplier<ICommand> cmd) throws Exception {
        Solver_test s = new Solver_test(config, "test");
        Assert.assertTrue(s.start().isOK());
        IParser ps = config.smtFactory.createParser(config, config.smtFactory.createSource(prelude, null));
        for (ICommand pc; (pc = ps.parseCommand()) != null; ) Assert.assertFalse(pc.execute(s).isError());
        IResponse r = cmd.get().execute(s);
        return r.isError() ? ((IResponse.IError) r).errorMsg() : "OK";
    }

    private String run(Supplier<ICommand> cmd) throws Exception {
        return run(DECLS, cmd);
    }

    private IExpr eq(IExpr lhs, IExpr rhs) {
        return f.fcn(f.symbol("="), lhs, rhs);
    }

    private IDeclaration decl(ISymbol s, ISort sort) {
        return f.declaration(s, sort);
    }

    @Test
    public void infoValues() throws Exception {
        Assert.assertEquals("The value of :status must be sat, unsat or unknown",
                run(() -> cf.set_info(f.keyword(":status"), f.symbol("foo"))));
        Assert.assertEquals("The value of :smt-lib-version must be a decimal",
                run(() -> cf.set_info(f.keyword(":smt-lib-version"), f.numeral(2))));
        Assert.assertEquals("The value of the :print-success option must be 'true' or 'false'",
                run("", () -> cf.set_option(f.keyword(":print-success"), f.numeral(5))));
    }

    @Test
    public void commandArguments() throws Exception {
        Assert.assertEquals("The argument to a push command is too large: 99999999999",
                run(() -> cf.push(f.numeral("99999999999"))));
        Assert.assertEquals("Expected an expression with Bool sort, not Int", run(() -> cf.check_sat_assuming(List.of(one))));
        Assert.assertEquals("OK", run(() -> cf.check_sat_assuming(List.of())));
        Assert.assertEquals("Unknown constant symbol y",
                run("(set-option :produce-models true)" + DECLS + "(check-sat)", () -> cf.get_value(List.of(f.symbol("y")))));
        Assert.assertEquals("No logic file found for NOPE", run("", () -> cf.set_logic(f.symbol("NOPE"))));
    }

    @Test
    public void sortsAndDeclarations() throws Exception {
        Assert.assertEquals("Declared sort of the result does not match the sort of the expression: Int vs. Bool",
                run(() -> cf.define_fun(f.symbol("g"), List.of(), intSort, f.symbol("true"))));
        Assert.assertEquals("The sort symbol Array expects 2 arguments, not 1",
                run(() -> cf.declare_fun(f.symbol("g"), List.of(), sf.createSortExpression(f.symbol("Array"), intSort))));
        Assert.assertEquals("No such sort symbol declared: Foo",
                run(() -> cf.declare_fun(f.symbol("g"), List.of(), sf.createSortExpression(f.symbol("Foo")))));
        Assert.assertEquals("A bit-vector sort must have exactly one numeral",
                run(() -> cf.declare_fun(f.symbol("g"), List.of(), sf.createSortExpression(f.id(f.symbol("BitVec"), List.of(x))))));
        Assert.assertEquals("Duplicate sort parameters: x",
                run(() -> cf.define_sort(f.symbol("S"), List.of(sf.createSortParameter(x), sf.createSortParameter(x)), intSort)));
        Assert.assertEquals("No such sort symbol declared: Y",
                run(() -> cf.define_sort(f.symbol("S"), List.of(), sf.createSortExpression(f.symbol("Y")))));
        Assert.assertEquals("Constructor k is already defined",
                run(() -> cf.declare_datatype(f.sortDeclaration(f.symbol("E"), f.numeral(0)),
                        f.datatype(List.of(f.constructor(f.symbol("k"), List.of()), f.constructor(f.symbol("k"), List.of())), null))));
    }

    @Test
    public void applications() throws Exception {
        Assert.assertEquals("Argument 1 of f has sort Bool, expected Int",
                run(() -> cf.assertCommand(eq(f.fcn(f.symbol("f"), f.symbol("true")), one))));
        Assert.assertEquals("The function symbol f takes one argument",
                run(() -> cf.assertCommand(eq(f.fcn(f.symbol("f"), one, two), one))));
        Assert.assertEquals("Unknown constant symbol g", run(() -> cf.assertCommand(f.symbol("g"))));
        Assert.assertEquals("Expected an expression with Bool sort, not Int", run(() -> cf.assertCommand(one)));
        Assert.assertEquals("p has result sort Bool, expected Int (from the `as` qualifier)",
                run(() -> cf.assertCommand(eq(f.id(p, intSort), one))));
        Assert.assertEquals("The extract identifier should have two numeral indices",
                run(() -> cf.assertCommand(eq(f.fcn(f.id(f.symbol("extract"), List.of(f.numeral(3))), b), b))));
        Assert.assertEquals("The end index must be less than the length of the argument sort: 9 vs. 8",
                run(() -> cf.assertCommand(eq(f.fcn(f.id(f.symbol("extract"), List.of(f.numeral(9), f.numeral(5))), b), f.binary("1111")))));
        Assert.assertEquals("The bv5 identifier should have one numeral index",
                run(() -> cf.assertCommand(eq(f.id(f.symbol("bv5"), List.of(x)), b))));
        Assert.assertEquals("The expression contains an error node: boom", run(() -> cf.assertCommand(f.error("boom"))));
    }

    @Test
    public void binders() throws Exception {
        Assert.assertEquals("Parameter list has a duplicate name: x",
                run(() -> cf.assertCommand(f.forall(List.of(decl(x, sf.Bool()), decl(x, sf.Bool())), x))));
        Assert.assertEquals("Parameter list has a duplicate name: x",
                run(() -> cf.assertCommand(f.let(List.of(f.binding(x, p), f.binding(x, q)), x))));
        Assert.assertEquals("The scrutinee of a match expression must be of a datatype sort, but has sort Bool",
                run(() -> cf.assertCommand(f.match(p, List.of(f.matchCase(f.pattern(c, List.of()), p))))));
        Assert.assertEquals("Unknown constructor: e",
                run(() -> cf.assertCommand(eq(f.match(c, List.of(f.matchCase(f.pattern(f.symbol("e"), List.of(x)), one))), one))));
        Assert.assertEquals("The constructor c takes no arguments, so its pattern is written without parentheses",
                run(() -> cf.assertCommand(eq(f.match(c, List.of(f.matchCase(new SMTExpr.Pattern(c, List.of(), true), one))), one))));
    }

    @Test
    public void annotations() throws Exception {
        Assert.assertEquals("Symbol q is already defined", run(() -> cf.assertCommand(f.attributedExpr(p, f.keyword(":named"), q))));
        Assert.assertEquals("The expression being named is not closed - this symbol is a variable: x",
                run(() -> cf.assertCommand(f.forall(List.of(decl(x, sf.Bool())), f.attributedExpr(x, f.keyword(":named"), f.symbol("n"))))));
        Assert.assertEquals("Expected a symbol after :named",
                run(() -> cf.assertCommand(f.attributedExpr(p, f.keyword(":named"), f.unquotedString("n")))));
        Assert.assertEquals("Expected a symbol after :named",
                run(() -> cf.assertCommand(f.attributedExpr(p, f.keyword(":named"), new Sexpr.Seq(List.<ISexpr>of(new Sexpr.Token<>("a")))))));
        Assert.assertEquals("A :pattern may only annotate the body of a forall or exists",
                run(() -> cf.assertCommand(f.attributedExpr(p, f.keyword(":pattern"), f.numeral(1)))));
        Assert.assertEquals("Expected a sequence after :pattern",
                run(() -> cf.assertCommand(f.forall(List.of(decl(x, sf.Bool())), f.attributedExpr(x, f.keyword(":pattern"), f.numeral(1))))));
        // a user attribute's value may be any s-expression
        Assert.assertEquals("OK", run(() -> cf.assertCommand(f.attributedExpr(p, f.keyword(":foo"),
                new Sexpr.Seq(List.<ISexpr>of(new Sexpr.Token<>("a"), new Sexpr.Token<>(1)))))));
    }

    @Test
    public void higherOrder() throws Exception {
        Assert.assertEquals("Left-associative application of @ fails at the application to arguments 1-2: has sort Int, expected sort family ->",
                run(() -> cf.assertCommand(eq(f.fcn(f.symbol("@"), f.lambda(List.of(decl(x, intSort)), x), one, two), one))));
        Assert.assertEquals("A function signature is not a sort: (-> Int Int)",
                run(() -> cf.declare_const(f.symbol("g"), sf.createFcnSort(new ISort[]{intSort}, intSort))));
    }
}
