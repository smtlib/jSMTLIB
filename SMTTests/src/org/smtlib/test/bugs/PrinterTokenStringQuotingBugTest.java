package org.smtlib.test.bugs;

import java.io.StringWriter;
import java.util.List;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.IExpr;
import org.smtlib.SMT;
import org.smtlib.sexpr.ISexpr;
import org.smtlib.sexpr.Printer;
import org.smtlib.sexpr.Sexpr;

/**
 * Issue #87: a string-valued token in an API-built s-expression printed unquoted, so text with a
 * double quote did not reparse. Since #172 the leaves of such a list are the factory's typed nodes,
 * printed as in a term.
 * <p>
 * A JUnit test: an API-built s-expression has no parser path.
 */
public class PrinterTokenStringQuotingBugTest {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private final SMT.Configuration config = new SMT.Configuration();
    private final IExpr.IFactory f = config.exprFactory;

    private String print(ISexpr leaf) throws Exception {
        StringWriter sw = new StringWriter();
        Printer.write(config, sw, new Sexpr.Seq(List.of(leaf)));
        return sw.toString();
    }

    @Test
    public void stringLiteralIsQuotedAndEscaped() throws Exception {
        String raw = "say \"hi\"";
        Assert.assertEquals("(" + config.utils.quote(raw) + ")", print(f.unquotedString(raw)));
    }

    @Test
    public void simpleSymbolStaysBare() throws Exception {
        Assert.assertEquals("(hello)", print(f.symbol("hello")));
    }

    @Test
    public void numeralIsUnaffected() throws Exception {
        Assert.assertEquals("(42)", print(f.numeral(42)));
    }
}
