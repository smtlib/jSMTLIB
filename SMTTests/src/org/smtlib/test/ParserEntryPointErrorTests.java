package org.smtlib.test;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;
import org.smtlib.IParser;
import org.smtlib.IResponse;
import org.smtlib.SMT;

/** The parser's entry points report a parse error and return null; they do not throw (#207, B4).
 *  Each reports exactly one error through the log and records it as lastError(). */
public class ParserEntryPointErrorTests {

    private SMT.Configuration config;
    private JUnitListener listener;

    @Before
    public void setUp() {
        config = new SMT.Configuration();
        listener = new JUnitListener();
        config.log.clearListeners();
        config.log.addListener(listener);
    }

    private IParser parser(String text) {
        return config.smtFactory.createParser(config, config.smtFactory.createSource(text, null));
    }

    /** The one logged error, which must also be the parser's lastError() */
    private void assertReportedOnce(IParser p, String message) {
        Assert.assertEquals(String.valueOf(listener.msgs), 1, listener.msgs.size());
        IResponse r = listener.msgs.get(0);
        Assert.assertTrue(String.valueOf(r), r instanceof IResponse.IError);
        Assert.assertEquals(message, ((IResponse.IError)r).errorMsg());
        Assert.assertSame(r, p.lastError());
    }

    @Test
    public void parseExpr() throws Exception {
        IParser p = parser(")");
        Assert.assertNull(p.parseExpr());
        assertReportedOnce(p, "Expected an expression here");
    }

    @Test
    public void parseExprNested() throws Exception {
        // An error inside a term is reported once, for the whole term, not again at each level
        IParser p = parser("(and (or a ) (not");
        Assert.assertNull(p.parseExpr());
        Assert.assertEquals(String.valueOf(listener.msgs), 1, listener.msgs.size());
        Assert.assertSame(listener.msgs.get(0), p.lastError());
    }

    @Test
    public void parseKeyword() throws Exception {
        IParser p = parser("abc");
        Assert.assertNull(p.parseKeyword());
        assertReportedOnce(p, "Expected a keyword (beginning with a colon) here, instead of a symbol");
    }

    @Test
    public void parseAttributeValue() throws Exception {
        IParser p = parser(":k");
        Assert.assertNull(p.parseAttributeValue());
        assertReportedOnce(p, "Expected an attribute value here, instead of a keyword");
    }

    @Test
    public void parseLogic() throws Exception {
        IParser p = parser("(notlogic L)");
        Assert.assertNull(p.parseLogic());
        assertReportedOnce(p, "Faulty logic definition: should have the keyword 'logic' as the first token");
    }

    @Test
    public void parseTheory() throws Exception {
        IParser p = parser("(nottheory T)");
        Assert.assertNull(p.parseTheory());
        assertReportedOnce(p, "Faulty theory definition: should have the keyword 'theory' as the first token");
    }

    @Test
    public void parseScript() throws Exception {
        IParser p = parser("((set-logic QF_LIA)");
        Assert.assertNull(p.parseScript());
        assertReportedOnce(p, "Unexpected end of input: the script is missing its closing parenthesis");
    }

    @Test
    public void entryPointsStillParse() throws Exception {
        Assert.assertNotNull(parser("(+ 1 2)").parseExpr());
        Assert.assertNotNull(parser(":named").parseKeyword());
        Assert.assertNotNull(parser("(a b)").parseAttributeValue());
        Assert.assertTrue(String.valueOf(listener.msgs), listener.msgs.isEmpty());
    }
}
