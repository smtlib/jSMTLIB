package org.smtlib.test;

import java.io.StringWriter;
import java.util.Collections;
import java.util.List;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.*;
import org.smtlib.IExpr.IAttribute;
import org.smtlib.IExpr.INumeral;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.sexpr.Printer;
import org.smtlib.sexpr.Sexpr;

/**
 * Covers the parts of {@code org.smtlib.sexpr.Printer} that {@link RoundTripTest}
 * cannot reach:
 * <ul>
 * <li>{@link ISort.IFamily}, {@link ISort.IAbbreviation}, and {@link ISort.IFcnSort} are
 * symbol-table <em>definition</em> objects (see {@link ISort.IDefinition}) - a
 * {@code declare-sort}/{@code define-sort} command prints its own name/arity/parameter
 * fields directly (see {@code Printer.visit(ICommand.Ideclare_sort)} and
 * {@code visit(ICommand.Idefine_sort)}), never by way of one of these objects, and a sort
 * *reference* is always an {@link ISort.IApplication} (possibly zero-arity), never a bare
 * {@code IFamily}. So these three kinds of sort can never appear in a parsed command's
 * write() output, and {@link RoundTripTest}'s command-level round-tripping structurally
 * cannot exercise them - they are only ever printed via direct {@code toString()}/{@code
 * accept()} calls, which is what this test does instead. ({@link ISort.IApplication} and
 * {@link ISort.IParameter}, by contrast, are already covered by {@link RoundTripTest} via
 * {@code roundtrip.smt2}'s sort-valued command arguments and {@code define-sort} parameter
 * lists respectively.)
 * <li>{@link ILogic}/{@link ITheory} are parsed and printed independently of the
 * {@link ICommand} stream (see {@code IParser.parseLogic()}/{@code parseTheory()}), so they
 * need their own round-trip coverage.
 * <li>The structured {@link IResponse} subtypes ({@code IAssertionsResponse},
 * {@code IAssignmentResponse}, {@code IProofResponse}, {@code IValueResponse},
 * {@code IUnsatCoreResponse}, {@code IUnsatAssumptionsResponse}, {@code IAttributeList})
 * are solver-side results, built via {@code IResponse.IFactory} in Java code (e.g. a
 * {@code get-value} command execution), never parsed from command/logic/theory text - so
 * they need direct construction too.
 * <li>{@code Sexpr.Token} (in {@code org.smtlib.sexpr.Sexpr}) is never
 * constructed by the parser either - the parser builds the real typed leaf AST classes
 * directly instead of going through {@code ISexpr.IToken} (see issue #84, which removed
 * {@code ISexpr.IFactory} on this basis but kept {@code Sexpr.Token} itself as legitimate
 * directly-constructible public API).
 * <li>{@link Printer.WithLines} has no callers anywhere in the codebase, so it needs its
 * own direct test to confirm the line-numbering behavior it adds actually works.
 * </ul>
 */
public class PrinterCoverageTest {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    SMT.Configuration config;

    @Before
    public void init() {
        config = new SMT.Configuration();
    }

    @Test
    public void sortFamily() throws Exception {
        ISymbol name = config.exprFactory.symbol("MySort");
        INumeral arity = config.exprFactory.numeral(2);
        ISort.IFamily family = config.sortFactory.createSortFamily(name, arity, null);
        // A family is referenced by its bare identifier; the full
        // "(declare-sort name arity)" syntax is assembled by the declare-sort
        // command's own write(), never by printing an IFamily.
        Assert.assertEquals("MySort", family.toString());
    }

    @Test
    public void sortAbbreviation() throws Exception {
        ISymbol name = config.exprFactory.symbol("MyAbbrev");
        ISort.IParameter param = config.sortFactory.createSortParameter(config.exprFactory.symbol("T"));
        java.util.List<ISort.IParameter> params = java.util.Collections.singletonList(param);
        ISort.IAbbreviation abbrev = config.sortFactory.createSortAbbreviation(name, params, config.sortFactory.Bool());
        Assert.assertEquals("(MyAbbrev (T) Bool)", abbrev.toString());
    }

    @Test
    public void fcnSort() throws Exception {
        // Printed as the SMT-LIB 2.7 map sort; a constant's function sort is just its sort
        ISort fcnSort = config.sortFactory.createFcnSort(
                new ISort[] { config.sortFactory.Bool(), config.sortFactory.Bool() },
                config.sortFactory.Bool());
        Assert.assertEquals("(-> Bool Bool Bool)", fcnSort.toString());
        ISort constSort = config.sortFactory.createFcnSort(new ISort[0], config.sortFactory.Bool());
        Assert.assertEquals("Bool", constSort.toString());
    }

    /** Parses a (logic ...) definition and confirms the printed form exactly reproduces
     * the input: attributes in source order, duplicate keywords kept. */
    @Test
    public void logicRoundTrip() throws Exception {
        String text = "(logic MyTestLogic :written-by \"Cesare Tinelli\" :extensions \"e\" :notes \"a\" :date \"x\" :notes \"b\" :smt-lib-version 2.7)";
        ISource source = config.smtFactory.createSource(text, "logicRoundTrip");
        IParser parser = new org.smtlib.sexpr.Parser(config, source);
        ILogic logic = parser.parseLogic();
        Assert.assertNotNull(logic);
        StringWriter sw = new StringWriter();
        org.smtlib.sexpr.Printer.write(config, sw, logic);
        Assert.assertEquals(text, sw.toString());
    }

    /** Parses a (theory ...) definition and confirms the printed form exactly reproduces
     * the input: attributes in source order, duplicate keywords kept. */
    @Test
    public void theoryRoundTrip() throws Exception {
        String text = "(theory MyTestTheory :written-by \"Cesare Tinelli\" :definition \"d\" :notes \"a\" :date \"x\" :notes \"b\" :smt-lib-version 2.7)";
        ISource source = config.smtFactory.createSource(text, "theoryRoundTrip");
        IParser parser = new org.smtlib.sexpr.Parser(config, source);
        ITheory theory = parser.parseTheory();
        Assert.assertNotNull(theory);
        StringWriter sw = new StringWriter();
        org.smtlib.sexpr.Printer.write(config, sw, theory);
        Assert.assertEquals(text, sw.toString());
    }

    @Test
    public void errorResponse() throws Exception {
        IResponse.IError err = config.responseFactory.error("bad thing");
        Assert.assertEquals("(error \"bad thing\")", err.toString());
    }

    @Test
    public void assertionsResponse() throws Exception {
        List<IExpr> exprs = Collections.singletonList((IExpr) config.exprFactory.symbol("true"));
        IResponse.IAssertionsResponse r = config.responseFactory.get_assertions_response(exprs);
        String eol = System.getProperty("line.separator");
        Assert.assertEquals("(" + eol + "true" + eol + ")", r.toString());
    }

    /** {@link org.smtlib.sexpr.Parser#parseAssertionList()} — used by
     *  {@code AbstractSolver.get_assertions()} to build a real {@link
     *  IResponse.IAssertionsResponse} from a get-assertions response's raw text, instead
     *  of falling through to the generic {@code parseResponse} (whose raw-sexpr fallback
     *  prints with different spacing than the real response type). */
    @Test
    public void parseAssertionList() throws Exception {
        String text = "(true false)";
        ISource source = config.smtFactory.createSource(text, "parseAssertionList");
        org.smtlib.sexpr.Parser parser = new org.smtlib.sexpr.Parser(config, source);
        List<IExpr> exprs = parser.parseAssertionList();
        IResponse.IAssertionsResponse r = config.responseFactory.get_assertions_response(exprs);
        String eol = System.getProperty("line.separator");
        Assert.assertEquals("(" + eol + "true" + eol + "false" + eol + ")", r.toString());
    }

    @Test
    public void assignmentResponse() throws Exception {
        List<IResponse.IPair<ISymbol, Boolean>> pairs = Collections.singletonList(
                config.responseFactory.pair(config.exprFactory.symbol("x"), Boolean.TRUE));
        IResponse.IAssignmentResponse r = config.responseFactory.get_assignment_response(pairs);
        Assert.assertEquals("((x true))", r.toString());
    }

    /** {@link org.smtlib.sexpr.Parser#parseAssignmentList()} — same rationale as
     *  {@link #parseAssertionList()}, for {@code AbstractSolver.get_assignment()}. */
    @Test
    public void parseAssignmentList() throws Exception {
        String text = "((p true) (q false))";
        ISource source = config.smtFactory.createSource(text, "parseAssignmentList");
        org.smtlib.sexpr.Parser parser = new org.smtlib.sexpr.Parser(config, source);
        List<IResponse.IPair<ISymbol, Boolean>> pairs = parser.parseAssignmentList();
        IResponse.IAssignmentResponse r = config.responseFactory.get_assignment_response(pairs);
        Assert.assertEquals("((p true) (q false))", r.toString());
    }

    private IResponse.IProofResponse proof(String text) throws Exception {
        ISource source = config.smtFactory.createSource(text, "proof");
        return config.responseFactory.get_proof_response(new org.smtlib.sexpr.Parser(config, source).parseSexpr());
    }

    @Test
    public void proofResponse() throws Exception {
        // smtinterpol style: not a list of lists, so one line
        String text = "(! (res p (assume |weird name|) (and- 0 .cse0)) :proves () :rup)";
        Assert.assertEquals(text, proof(text).toString());
    }

    @Test
    public void proofResponseDeep() throws Exception {
        // Deeper than a recursive parser or printer could handle
        int n = 50000;
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < n; i++) sb.append("(a ");
        sb.append("b");
        for (int i = 0; i < n; i++) sb.append(")");
        String text = sb.toString();
        Assert.assertEquals(text, proof(text).toString());
    }

    @Test
    public void seqDeep() throws Exception {
        // visit(ISeq) at a depth beyond the Java stack (#132)
        int n = 50000;
        StringBuilder text = new StringBuilder();
        StringBuilder expected = new StringBuilder();
        for (int i = 0; i < n; i++) {
            text.append("(a ");
            expected.append("(a ");
        }
        text.append("b");
        expected.append("b");
        for (int i = 0; i < n; i++) {
            text.append(")");
            expected.append(")");
        }
        ISource source = config.smtFactory.createSource(text.toString(), "seq");
        org.smtlib.sexpr.ISexpr seq = new org.smtlib.sexpr.Parser(config, source).parseSexpr();
        StringWriter sw = new StringWriter();
        Printer.write(config, sw, seq);
        Assert.assertEquals(expected.toString(), sw.toString());
    }

    @Test(timeout = 10000)
    public void proofResponseLong() throws Exception {
        // A long flat list (cvc5 writes one element per step); quadratic printing would time out
        int n = 200000;
        StringBuilder sb = new StringBuilder("(! a");
        for (int i = 0; i < n; i++) sb.append(" a").append(i);
        String text = sb.append(")").toString();
        Assert.assertEquals(text, proof(text).toString());
    }

    @Test
    public void proofResponseSteps() throws Exception {
        // cvc5 and z3 style: a list of lists, one element per line
        IResponse.IProofResponse r = proof("((assume @p1 false)\n  (step @p2 :rule (_ th-lemma 1) :premises (@p1)))");
        Assert.assertEquals("(" + Printer.eol + "(assume @p1 false)" + Printer.eol
                + "(step @p2 :rule (_ th-lemma 1) :premises (@p1))" + Printer.eol + ")", r.toString());
    }

    @Test
    public void valueResponse() throws Exception {
        List<IResponse.IPair<IExpr, IExpr>> pairs = Collections.singletonList(
                config.responseFactory.pair((IExpr) config.exprFactory.symbol("x"), (IExpr) config.exprFactory.numeral(1)));
        IResponse.IValueResponse r = config.responseFactory.get_value_response(pairs);
        Assert.assertEquals("((x 1))", r.toString());
    }

    /** {@link org.smtlib.sexpr.Parser#parseValueList()} — same rationale as
     *  {@link #parseAssertionList()}, for {@code AbstractSolver.get_value(IExpr...)}.
     *  Before this, a real get-value response fell through to the generic sexpr fallback
     *  and printed as {@code "( ( x 1 ) )"} instead of the canonical {@code "((x 1))"}. */
    @Test
    public void parseValueList() throws Exception {
        String text = "((x 1) (y 2))";
        ISource source = config.smtFactory.createSource(text, "parseValueList");
        org.smtlib.sexpr.Parser parser = new org.smtlib.sexpr.Parser(config, source);
        List<IResponse.IPair<IExpr, IExpr>> pairs = parser.parseValueList();
        IResponse.IValueResponse r = config.responseFactory.get_value_response(pairs);
        Assert.assertEquals("((x 1) (y 2))", r.toString());
    }

    @Test
    public void unsatCoreResponse() throws Exception {
        List<ISymbol> names = Collections.singletonList(config.exprFactory.symbol("a"));
        IResponse.IUnsatCoreResponse r = config.responseFactory.get_unsat_core_response(names);
        Assert.assertEquals("(a)", r.toString());
    }

    /** {@link org.smtlib.sexpr.Parser#parseSymbolList()} — same rationale as
     *  {@link #parseAssertionList()}, for {@code AbstractSolver.get_unsat_core()} and
     *  {@code get_unsat_assumptions()}. */
    @Test
    public void parseSymbolList() throws Exception {
        String text = "(a b)";
        ISource source = config.smtFactory.createSource(text, "parseSymbolList");
        org.smtlib.sexpr.Parser parser = new org.smtlib.sexpr.Parser(config, source);
        List<ISymbol> names = parser.parseSymbolList();
        IResponse.IUnsatCoreResponse r = config.responseFactory.get_unsat_core_response(names);
        Assert.assertEquals("(a b)", r.toString());
    }

    @Test
    public void unsatAssumptionsResponse() throws Exception {
        List<IExpr> assumptions = Collections.singletonList(config.exprFactory.symbol("a"));
        IResponse.IUnsatAssumptionsResponse r = config.responseFactory.get_unsat_assumptions_response(assumptions);
        Assert.assertEquals("(a)", r.toString());
    }

    /** {@link org.smtlib.sexpr.Parser#parseTermList()}, for {@code AbstractSolver.get_unsat_assumptions()}:
     *  an unsat assumption may be a negated symbol (A59). */
    @Test
    public void parseTermList() throws Exception {
        ISource source = config.smtFactory.createSource("(p (not q))", "parseTermList");
        List<IExpr> assumptions = new org.smtlib.sexpr.Parser(config, source).parseTermList();
        IResponse.IUnsatAssumptionsResponse r = config.responseFactory.get_unsat_assumptions_response(assumptions);
        Assert.assertEquals("(p (not q))", r.toString());
    }

    @Test
    public void attributeListResponse() throws Exception {
        IAttribute<?> attr = config.exprFactory.attribute(
                config.exprFactory.keyword(":status"), config.exprFactory.symbol("sat"));
        IResponse.IAttributeList r = config.responseFactory.get_info_response(attr);
        Assert.assertEquals("(:status sat)", r.toString());
    }

    @Test
    public void sexprToken() throws Exception {
        Sexpr.Token<String> token = new Sexpr.Token<>("hello");
        Assert.assertEquals("hello", token.toString());
    }

    /** A bare token containing a bar would start a quoted symbol when re-read, so it is printed quoted */
    @Test
    public void sexprTokenWithBar() throws Exception {
        Assert.assertEquals("\"a|b\"", new Sexpr.Token<>("a|b").toString());
    }

    /** {@link Printer.WithLines} has no callers anywhere in the codebase; this confirms it
     * still works - printing a script the same way the base {@link Printer} does, except
     * with each top-level command prefixed by its 1-based position. Exercises the
     * {@code Writer} and {@code PrintStream} overloads of the static {@code write()}, plus
     * the instance {@code newPrinter()}/{@code print()} path - all three must agree. */
    @Test
    public void withLines() throws Exception {
        String text = "((set-logic QF_UF)(declare-fun p () Bool)(assert p))";
        ISource source = config.smtFactory.createSource(text, "withLines");
        IParser parser = new org.smtlib.sexpr.Parser(config, source);
        ICommand.IScript script = parser.parseScript();
        Assert.assertNotNull(script);
        List<ICommand> commands = script.commands();
        Assert.assertEquals(3, commands.size());

        String eol = System.getProperty("line.separator");
        StringBuilder expected = new StringBuilder("(" + eol);
        int n = 0;
        for (ICommand c : commands) {
            expected.append(++n).append(": ").append(c.toString()).append(eol);
        }
        expected.append(")");

        StringWriter sw = new StringWriter();
        Printer.WithLines.write(config, sw, script);
        Assert.assertEquals(expected.toString(), sw.toString());

        java.io.ByteArrayOutputStream baos = new java.io.ByteArrayOutputStream();
        Printer.WithLines.write(config, new java.io.PrintStream(baos), script);
        Assert.assertEquals(expected.toString(), baos.toString());

        // newPrinter() creates a fresh printer of the same (WithLines) type, as IPrinter
        // promises; print() drives it through the same visitor path as write() above.
        Printer.WithLines seed = new Printer.WithLines(config, new StringWriter());
        StringWriter sw2 = new StringWriter();
        Printer.WithLines fresh = seed.newPrinter(sw2);
        fresh.print(script);
        Assert.assertEquals(expected.toString(), sw2.toString());

        // toString() prints with a printer of the receiver's type (#207)
        Assert.assertEquals(expected.toString(), seed.toString(script));
    }
}
