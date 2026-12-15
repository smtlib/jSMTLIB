/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.test;

import java.io.ByteArrayInputStream;
import java.io.File;
import java.io.FileNotFoundException;
import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;
import org.junit.rules.Timeout;
import org.smtlib.ISource;
import org.smtlib.SMT;
import org.smtlib.impl.Pos;

/** Pos.Source's line methods (lineNumber, lineBeginning, textLine) against a model of a text's lines, at every
 *  position of tricky texts, for each kind of source (a string, a stream, a file), with the positions asked in
 *  several orders (lineNumber resumes counting where it last stopped); and location() and close() (#177).
 *  <p>
 *  The model (#192): a line terminator is \n, \r, or \r\n, and belongs to the line it ends; a text that is
 *  empty or ends with a terminator has a last, empty line at its end; a position at or past the end of the
 *  text is on the last line. */
public class PosSourceModelTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);
    @Rule public TemporaryFolder tmp = new TemporaryFolder();

    private static final String EOL = System.lineSeparator();
    private final SMT.Configuration config = new SMT.Configuration();

    static final String[] TEXTS = {
        "", "a", "ab", "\n", "\r", "\r\n", "\n\r", "\n\n", "\r\r", "\r\n\r\n",
        "ab\ncd", "ab\ncd\n", "ab\r\ncd", "ab\r\ncd\r\n", "a\rb", "a\rb\r", "ab\r",
        "a\n\rb", "a\n\nb", "a\r\r\nb", "\nab", "\r\nab", "(assert true)\n(check-sat)\n",
    };

    /** The lines of the text, each as {start, end}: end is one past its terminator, if it has one */
    static List<int[]> lines(String t) {
        List<int[]> ls = new ArrayList<>();
        int start = 0;
        int i = 0;
        while (i < t.length()) {
            char c = t.charAt(i);
            if (c == '\n' || c == '\r') {
                int end = i + 1;
                if (c == '\r' && end < t.length() && t.charAt(end) == '\n') end++;
                ls.add(new int[] { start, end });
                start = end;
                i = end;
            } else {
                i++;
            }
        }
        ls.add(new int[] { start, t.length() }); // the last line: empty if the text ends with a terminator
        return ls;
    }

    /** The index of the line that position p is on */
    static int lineIndex(List<int[]> ls, int p) {
        for (int k = 0; k < ls.size(); k++) if (p < ls.get(k)[1]) return k;
        return ls.size() - 1;
    }

    /** What the methods should give at p, as "line N begins B text T" */
    static String expected(String t, int p) {
        List<int[]> ls = lines(t);
        int k = lineIndex(ls, p);
        String text = t.substring(ls.get(k)[0], ls.get(k)[1]);
        if (!text.endsWith("\n") && !text.endsWith("\r")) text += EOL;
        return "line " + (k + 1) + " begins " + ls.get(k)[0] + " text " + show(text);
    }

    static String actual(ISource s, int p) {
        try {
            return "line " + s.lineNumber(p) + " begins " + s.lineBeginning(p) + " text " + show(s.textLine(p));
        } catch (RuntimeException e) {
            return "throws " + e;
        }
    }

    static String show(String s) {
        return "\"" + s.replace("\r", "\\r").replace("\n", "\\n") + "\"";
    }

    interface Maker { ISource make(String text) throws Exception; }

    private ISource string(String t) {
        return new Pos.Source(t, "string");
    }

    private ISource stream(String t) {
        return new Pos.Source(config, new ByteArrayInputStream(t.getBytes(StandardCharsets.UTF_8)), "stream");
    }

    private ISource file(String t) throws Exception {
        File f = tmp.newFile();
        Files.writeString(f.toPath(), t);
        return new Pos.Source(config, f);
    }

    /** Every position of every text, from 0 to one past the end, asked of a fresh source in each order; the
     *  mismatches, one line each */
    private List<String> mismatches(String kind, Maker maker) throws Exception {
        List<String> bad = new ArrayList<>();
        for (String t : TEXTS) {
            int n = t.length() + 2;
            int[][] orders = new int[3][n];
            for (int i = 0; i < n; i++) {
                orders[0][i] = i;
                orders[1][i] = n - 1 - i;
                orders[2][i] = (i * 7 + 3) % n; // a mixed order, a permutation unless n is a multiple of 7
            }
            String[] names = { "ascending", "descending", "mixed" };
            for (int o = 0; o < orders.length; o++) {
                ISource s = maker.make(t);
                for (int p : orders[o]) {
                    String want = expected(t, p);
                    String got = actual(s, p);
                    if (!want.equals(got)) {
                        bad.add(kind + " " + show(t) + " at " + p + " (" + names[o] + "): expected " + want + ", got " + got);
                    }
                }
                s.close();
            }
        }
        return bad;
    }

    @Test
    public void aStringSourceFollowsTheModel() throws Exception {
        List<String> bad = mismatches("string", this::string);
        Assert.assertTrue(bad.size() + " mismatches:\n" + String.join("\n", bad), bad.isEmpty());
    }

    @Test
    public void aStreamSourceFollowsTheModel() throws Exception {
        List<String> bad = mismatches("stream", this::stream);
        Assert.assertTrue(bad.size() + " mismatches:\n" + String.join("\n", bad), bad.isEmpty());
    }

    @Test
    public void aFileSourceFollowsTheModel() throws Exception {
        List<String> bad = mismatches("file", this::file);
        Assert.assertTrue(bad.size() + " mismatches:\n" + String.join("\n", bad), bad.isEmpty());
    }

    /** location() is what the source was given: an object, or a file's path */
    @Test
    public void locationIsWhatTheSourceWasGiven() throws Exception {
        Object marker = new Object();
        Assert.assertSame(marker, new Pos.Source("x", marker).location());
        Assert.assertNull(new Pos.Source("x", null).location());
        Assert.assertSame(marker, new Pos.Source(config, new ByteArrayInputStream(new byte[0]), marker).location());
        File f = tmp.newFile("in.smt2");
        Assert.assertEquals(f.getPath(), new Pos.Source(config, f).location());
    }

    /** A file source reads the file's text; a missing file is FileNotFoundException */
    @Test
    public void aFileSourceReadsTheFile() throws Exception {
        File f = tmp.newFile("in.smt2");
        Files.writeString(f.toPath(), "(check-sat)\n(exit)\n");
        Pos.Source s = new Pos.Source(config, f);
        StringBuilder read = new StringBuilder();
        for (int i = 0; i < 19; i++) read.append(s.charAt(i));
        Assert.assertEquals("(check-sat)\n(exit)\n", read.toString());
        s.close();
        try {
            new Pos.Source(config, new File(tmp.getRoot(), "no-such-file.smt2"));
            Assert.fail("opened a missing file");
        } catch (FileNotFoundException e) {
            // expected
        }
    }

    /** close() closes what a stream source reads from, and may be called again; a string source has nothing
     *  to close */
    @Test
    public void closeClosesTheStream() throws Exception {
        boolean[] closed = { false };
        InputStream in = new ByteArrayInputStream("(check-sat)".getBytes(StandardCharsets.UTF_8)) {
            @Override public void close() throws IOException { closed[0] = true; super.close(); }
        };
        Pos.Source s = new Pos.Source(config, in, "stream");
        Assert.assertEquals('(', s.charAt(0));
        s.close();
        Assert.assertTrue("the stream was closed", closed[0]);
        s.close();
        new Pos.Source("x", null).close();
    }

    /** A stream that fails to close: close() does not pass the failure on */
    @Test
    public void aFailedCloseIsIgnored() throws Exception {
        InputStream in = new ByteArrayInputStream(new byte[0]) {
            @Override public void close() throws IOException { throw new IOException("cannot close"); }
        };
        new Pos.Source(config, in, "stream").close();
    }
}
