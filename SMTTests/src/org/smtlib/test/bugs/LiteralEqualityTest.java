package org.smtlib.test.bugs;

import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.Content;
import org.smtlib.IExpr;
import org.smtlib.SMT;

/**
 * Binary and hex literals are bit-vectors whose width is their digit count, so equal literals have the
 * same width and value: #b01 differs from #b1 and #x00 from #x0. Hex digits are case-insensitive, so
 * #x0A is the same as #x0a (Content.same). Decimals denote rationals, so scale doesn't matter: 1.0 is the
 * same as 1.00.
 * <p>
 * A JUnit test because it checks Content.same, which no script output observes.
 */
public class LiteralEqualityTest {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private final SMT.Configuration config = new SMT.Configuration();

    private IExpr.IBinaryLiteral bin(String digits) { return config.exprFactory.binary(digits); }

    private IExpr.IHexLiteral hex(String digits) { return config.exprFactory.hex(digits); }
    private IExpr.IDecimal dec(String digits) { return config.exprFactory.decimal(digits); }

    private static void assertSame(IExpr.IIndex a, IExpr.IIndex b) {
        Assert.assertTrue(Content.same(a, b));
        Assert.assertTrue(Content.same(b, a));
    }

    @Test
    public void binaryWidthMatters() {
        Assert.assertFalse(Content.same(bin("01"), bin("1")));
        Assert.assertFalse(Content.same(bin("1"), bin("01")));
        Assert.assertFalse(Content.same(bin("000"), bin("0")));
    }

    @Test
    public void binarySameDigitsEqual() {
        assertSame(bin("0101"), bin("0101"));
        Assert.assertFalse(Content.same(bin("0101"), bin("0110")));
    }

    @Test
    public void hexWidthMatters() {
        Assert.assertFalse(Content.same(hex("00"), hex("0")));
        Assert.assertFalse(Content.same(hex("0A"), hex("a")));
        Assert.assertFalse(Content.same(hex("a"), hex("0A")));
    }

    @Test
    public void hexCaseInsensitive() {
        assertSame(hex("0A"), hex("0a"));
        assertSame(hex("DeadBeef"), hex("deadBEEF"));
        Assert.assertFalse(Content.same(hex("0A"), hex("0B")));
    }

    @Test
    public void binaryAndHexDiffer() {
        // #b1010 and #xa have the same value but are different literals
        Assert.assertFalse(Content.same(bin("1010"), hex("a")));
        Assert.assertFalse(Content.same(hex("a"), bin("1010")));
    }

    @Test
    public void decimalScaleDoesNotMatter() {
        Assert.assertTrue(Content.same(dec("1.0"), dec("1.00")));
        Assert.assertTrue(Content.same(dec("1.50"), dec("1.5")));
        Assert.assertFalse(Content.same(dec("1.0"), dec("1.5")));
    }
}
