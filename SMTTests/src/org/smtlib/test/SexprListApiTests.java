package org.smtlib.test;

import java.util.List;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.IExpr;
import org.smtlib.IParser;
import org.smtlib.SMT;
import org.smtlib.sexpr.ISexpr;
import org.smtlib.sexpr.Parser;

/** Parser.parseSexprList: a whole text read as one list of s-expressions, without interpreting
 *  it as commands (#172) */
public class SexprListApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private SMT.Configuration config;

    @Before
    public void setUp() {
        config = new SMT.Configuration();
    }

    private Parser parser(String text) {
        return new Parser(config, config.smtFactory.createSource(text, "SexprListApiTests"));
    }

    private String print(ISexpr e) {
        return config.defaultPrinter.toString(e);
    }

    /** Each command is one element; leaves are the typed nodes; nothing is checked as SMT-LIB */
    @Test
    public void readsEveryCommand() throws Exception {
        String text = "(set-info :source |a b|) ; comment\n"
                + "(declare-fun f (Int) Int)\n"
                + "(assert (= (f 1) 2.5 #x1F #b01 \"x y\"))\n"
                + "(not-a-command ())";
        ISexpr.ISeq seq = parser(text).parseSexprList();
        List<ISexpr> list = seq.sexprs();
        Assert.assertEquals(4, list.size());
        Assert.assertEquals("((set-info :source |a b|) (declare-fun f (Int) Int) "
                + "(assert (= (f 1) 2.5 #x1F #b01 \"x y\")) (not-a-command ()))", print(seq));
        List<ISexpr> setInfo = ((ISexpr.ISeq)list.get(0)).sexprs();
        Assert.assertTrue(setInfo.get(0) instanceof IExpr.ISymbol);
        Assert.assertTrue(setInfo.get(1) instanceof IExpr.IKeyword);
        Assert.assertTrue(setInfo.get(2) instanceof IExpr.ISymbol);
    }

    /** Top-level atoms are elements too */
    @Test
    public void topLevelAtoms() throws Exception {
        ISexpr.ISeq seq = parser("a 1 :k (b)").parseSexprList();
        Assert.assertEquals("(a 1 :k (b))", print(seq));
    }

    /** Text with no s-expression gives an empty list */
    @Test
    public void emptyText() throws Exception {
        Assert.assertTrue(parser("").parseSexprList().sexprs().isEmpty());
        Assert.assertTrue(parser("  ; only a comment\n").parseSexprList().sexprs().isEmpty());
    }

    private Parser.SexprListException failure(String text) throws Exception {
        try {
            parser(text).parseSexprList();
        } catch (Parser.SexprListException e) {
            return e;
        }
        Assert.fail("no exception for: " + text);
        return null;
    }

    /** A lexical error stops reading; the exception holds the elements completed before it */
    @Test
    public void lexicalErrorKeepsCompletedElements() throws Exception {
        Parser.SexprListException e = failure("(a b) c (d \"unterminated");
        Assert.assertEquals("((a b) c)", print(e.partial()));
        Assert.assertNotNull(e.pos());
        e = failure("(a) (b # c)");
        Assert.assertEquals("((a))", print(e.partial()));
    }

    /** Unbalanced parentheses stop reading the same way */
    @Test
    public void unbalancedParentheses() throws Exception {
        Assert.assertEquals("((a))", print(failure("(a) ) (b)").partial()));
        Assert.assertEquals("((a) b)", print(failure("(a) b (c (d)").partial()));
    }

    /** The exception is a ParserException, so callers that catch that need no change */
    @Test
    public void isAParserException() throws Exception {
        Assert.assertTrue(failure("(") instanceof IParser.ParserException);
    }
}
