package org.smtlib.test;

import java.math.BigDecimal;
import java.math.BigInteger;

import org.junit.Assert;
import org.junit.Test;
import org.junit.function.ThrowingRunnable;
import org.smtlib.IExpr;
import org.smtlib.SMT;
import org.smtlib.impl.SMTExpr;

/** A literal value that no SMT-LIB literal can denote is not constructible: the leaf
 *  constructor, and so every factory, throws IllegalArgumentException (#174). */
public class LiteralLegalityApiTests {

    final SMT.Configuration config = new SMT.Configuration();
    final IExpr.IFactory f = config.exprFactory;

    private static void rejects(String expectedMsg, ThrowingRunnable r) {
        IllegalArgumentException e = Assert.assertThrows(IllegalArgumentException.class, r);
        Assert.assertEquals(expectedMsg, e.getMessage());
    }

    @Test
    public void negativeNumeral() {
        rejects("A numeral may not be negative: -1", () -> f.numeral(-1));
        rejects("A numeral may not be negative: -5", () -> f.numeral("-5"));
        rejects("A numeral may not be negative: -2", () -> new SMTExpr.Numeral(-2));
        rejects("A numeral may not be negative: -3", () -> new SMTExpr.Numeral(BigInteger.valueOf(-3)));
        rejects("A numeral may not be negative: -4", () -> config.responseFactory.numericLiteral(-4));
    }

    @Test
    public void notANumeral() {
        rejects("Not a numeral: 1.5", () -> f.numeral("1.5"));
        rejects("Not a numeral: ", () -> f.numeral(""));
    }

    @Test
    public void okNumerals() {
        Assert.assertEquals(BigInteger.ZERO, f.numeral(0).value());
        Assert.assertEquals(new BigInteger("123456789012345678901234567890"),
                f.numeral("123456789012345678901234567890").value());
    }

    @Test
    public void negativeDecimal() {
        rejects("A decimal may not be negative: -1.5", () -> f.decimal("-1.5"));
        rejects("A decimal may not be negative: -0.25", () -> new SMTExpr.Decimal(new BigDecimal("-0.25")));
    }

    @Test
    public void notADecimal() {
        rejects("Not a decimal: 1.x", () -> f.decimal("1.x"));
    }

    @Test
    public void okDecimals() {
        Assert.assertEquals("0.0", config.defaultPrinter.toString(f.decimal("0.0")));
        Assert.assertEquals("2.5", config.defaultPrinter.toString(f.decimal("2.5")));
    }

    @Test
    public void badBinary() {
        rejects("Not the digits of a binary literal: 012", () -> f.binary("012"));
        rejects("Not the digits of a binary literal: -1", () -> f.binary("-1"));
        rejects("Not the digits of a binary literal: +1", () -> f.binary("+1"));
        rejects("Not the digits of a binary literal: ", () -> f.binary(""));
        rejects("Not the digits of a binary literal: #b1", () -> new SMTExpr.BinaryLiteral("#b1"));
    }

    @Test
    public void badHex() {
        rejects("Not the digits of a hexadecimal literal: 1g", () -> f.hex("1g"));
        rejects("Not the digits of a hexadecimal literal: -1", () -> f.hex("-1"));
        rejects("Not the digits of a hexadecimal literal: ", () -> f.hex(""));
        rejects("Not the digits of a hexadecimal literal: #xff", () -> new SMTExpr.HexLiteral("#xff"));
    }

    @Test
    public void okBinaryAndHex() {
        Assert.assertEquals("#b0010", config.defaultPrinter.toString(f.binary("0010")));
        Assert.assertEquals(4, f.binary("0010").length());
        Assert.assertEquals("#x0aF", config.defaultPrinter.toString(f.hex("0aF")));
        Assert.assertEquals(BigInteger.valueOf(0xaf), f.hex("0aF").intValue());
    }
}
