package org.smtlib.test;

import java.io.StringReader;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.CharSequenceReader;
import org.smtlib.ISource;
import org.smtlib.SMT;
import org.smtlib.impl.Pos;

/** Pos.Source.lineBeginning and textLine: a line terminator belongs to the line it ends (#192 item 15) */
public class PosLineTests {

    private static ISource source(String text) {
        return new Pos.Source(text, null);
    }

    @Test
    public void midLine() {
        Assert.assertEquals(3, source("ab\ncde\n").lineBeginning(5));
    }

    @Test
    public void onLineFeed() {
        // position 6 is the \n ending "cde"
        Assert.assertEquals(3, source("ab\ncde\nf").lineBeginning(6));
        Assert.assertEquals("cde\n", source("ab\ncde\nf").textLine(6));
    }

    @Test
    public void onCarriageReturnLineFeed() {
        // positions 7 and 8 are the \r\n ending "cde"
        Assert.assertEquals(4, source("ab\r\ncde\r\nf").lineBeginning(7));
        Assert.assertEquals(4, source("ab\r\ncde\r\nf").lineBeginning(8));
    }

    @Test
    public void emptyLine() {
        // position 3 is the \n ending the empty second line
        Assert.assertEquals(3, source("ab\n\nc").lineBeginning(3));
    }

    @Test
    public void firstLine() {
        Assert.assertEquals(0, source("ab\ncd").lineBeginning(2));
        Assert.assertEquals(0, source("ab\ncd").lineBeginning(0));
    }

    /** A source read from a stream, whose end is found only by reading past it */
    private static ISource streamed(String text) {
        return new SMT.Configuration().smtFactory.createSource(new CharSequenceReader(new StringReader(text)), null);
    }

    /** At the end of a streamed input not yet read to its end: the line after the last terminator, if any */
    @Test
    public void endOfStreamedInput() {
        String eol = System.lineSeparator();
        Assert.assertEquals(0, streamed("(get-value (x))").lineBeginning(15));
        Assert.assertEquals("(get-value (x))" + eol, streamed("(get-value (x))").textLine(15));
        Assert.assertEquals(12, streamed("(check-sat)\n").lineBeginning(12));
        Assert.assertEquals(eol, streamed("(check-sat)\n").textLine(12));
    }

    /** An end-of-input error spans the position just past the end; lines are counted up to the end */
    @Test
    public void pastEndOfStreamedInput() {
        Assert.assertEquals(1, streamed("(set-logic QF_L ").lineNumber(17));
        Assert.assertEquals(2, streamed("(set-logic QF_UF)\n(").lineNumber(20));
        Assert.assertEquals(18, streamed("(set-logic QF_UF)\n(").lineBeginning(20));
    }
}
