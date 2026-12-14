package org.smtlib.test;

import java.util.List;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.IExpr;
import org.smtlib.SMT;
import org.smtlib.command.C_set_info;
import org.smtlib.sexpr.ISexpr;
import org.smtlib.sexpr.Parser;
import org.smtlib.sexpr.Sexpr;

/** An API-built s-expression has the factory's typed leaves, as a parsed one has the lexer's (#172) */
public class SexprLeavesApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private SMT.Configuration config;
    private IExpr.IFactory f;

    @Before
    public void setUp() {
        config = new SMT.Configuration();
        f = config.exprFactory;
    }

    private Sexpr.Seq seq(ISexpr... elements) {
        return new Sexpr.Seq(List.of(elements));
    }

    private String print(org.smtlib.INode n) {
        return config.defaultPrinter.toString(n);
    }

    private ISexpr parse(String text) throws Exception {
        return new Parser(config, config.smtFactory.createSource(text, "SexprLeavesApiTests")).parseSexpr();
    }

    /** Every kind of leaf prints as it does in a term, quoted where needed */
    @Test
    public void factoryLeavesPrintAsTokens() throws Exception {
        Sexpr.Seq s = seq(f.symbol("a b"), f.numeral(1), f.unquotedString("x y"), f.keyword(":k"),
                f.decimal("2.5"), f.binary("01"), f.hex("1F"), seq(f.symbol("c")));
        String text = "(|a b| 1 \"x y\" :k 2.5 #b01 #x1F (c))";
        Assert.assertEquals(text, print(s));
        Assert.assertEquals(text, print(parse(text)));
    }

    /** An API-built list is a set-info value, printed as the parsed one is */
    @Test
    public void setInfoValue() throws Exception {
        C_set_info c = new C_set_info(f.keyword(":note"), seq(f.symbol("a b"), f.numeral(1), f.unquotedString("x y"), f.keyword(":k")));
        Assert.assertEquals("(set-info :note (|a b| 1 \"x y\" :k))", print(c));
    }

    /** A string with a double quote is escaped; a symbol needing bars gets them (#87, now through the typed leaves) */
    @Test
    public void quotingInsideAList() throws Exception {
        String raw = "say \"hi\"";
        Assert.assertEquals("(" + config.utils.quote(raw) + " |say \"hi\"| hello 42)",
                print(seq(f.unquotedString(raw), f.symbol(raw), f.symbol("hello"), f.numeral(42))));
    }

    /** A parsed leaf is the typed node, so it can be tested as one */
    @Test
    public void parsedLeavesAreTypedNodes() throws Exception {
        List<ISexpr> list = ((ISexpr.ISeq)parse("(a 1 \"s\" :k)")).sexprs();
        Assert.assertTrue(list.get(0) instanceof IExpr.ISymbol);
        Assert.assertTrue(list.get(1) instanceof IExpr.INumeral);
        Assert.assertTrue(list.get(2) instanceof IExpr.IStringLiteral);
        Assert.assertTrue(list.get(3) instanceof IExpr.IKeyword);
    }
}
