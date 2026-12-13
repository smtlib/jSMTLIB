package org.smtlib.test;

import java.io.Reader;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.CharSequenceReader;
import org.smtlib.ICommand;
import org.smtlib.IParser;
import org.smtlib.IPos;
import org.smtlib.IResponse;
import org.smtlib.Log;
import org.smtlib.SMT;

/** A line of interactive input is handled when its line break arrives: a comment line, or a command whose
 *  closing parenthesis is on it, needs no lookahead at the next line (#92) */
public class InteractiveLookaheadTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    /** Gives one line per read, as a terminal does; reading past the last line runs onReadPast, then ends
     *  the input */
    private static final class Lines extends Reader {
        private final List<String> lines;
        private final Runnable onReadPast;
        boolean readPast = false;
        Lines(Runnable onReadPast, String... lines) {
            this.lines = new ArrayList<>(List.of(lines));
            this.onReadPast = onReadPast;
        }
        @Override public int read(char[] buf, int off, int len) {
            if (lines.isEmpty()) {
                if (!readPast) onReadPast.run();
                readPast = true;
                return -1;
            }
            String s = lines.remove(0);
            s.getChars(0, s.length(), buf, off);
            return s.length();
        }
        @Override public void close() {}
    }

    private static IParser parser(SMT.Configuration config, Reader r) {
        return config.smtFactory.createParser(config, config.smtFactory.createSource(new CharSequenceReader(r), null));
    }

    @Test
    public void aCommentLineIsReturnedWithoutReadingTheNextLine() throws Exception {
        SMT.Configuration config = new SMT().smtConfig;
        Lines lines = new Lines(() -> {}, "(echo \"x\")\n", "; c\n");
        IParser p = parser(config, lines);
        Assert.assertFalse(p.parseCommand() instanceof ICommand.Icomment);
        Assert.assertFalse(lines.readPast);
        ICommand c = p.parseCommand();
        Assert.assertTrue(c instanceof ICommand.Icomment);
        Assert.assertFalse("read past the comment line", lines.readPast);
        Assert.assertEquals("; c", ((IPos.IPosable) c).pos().source().chars()
                .subSequence(((IPos.IPosable) c).pos().charStart(), ((IPos.IPosable) c).pos().charEnd()).toString());
        Assert.assertNull(p.parseCommand());
    }

    @Test
    public void aCommentAfterTheLastCommandIsACommand() throws Exception {
        SMT.Configuration config = new SMT().smtConfig;
        IParser p = parser(config, new Lines(() -> {}, "(echo \"x\")\n", "\n  ; c\n", "\n"));
        Assert.assertFalse(p.parseCommand() instanceof ICommand.Icomment);
        Assert.assertTrue(p.parseCommand() instanceof ICommand.Icomment);
        Assert.assertNull(p.parseCommand());
        Assert.assertEquals("\n", p.peekToken().leadingTrivia());
    }

    private static final class Runner extends SMT {
        int run(IParser p) { return doParser(p); }
    }

    /** Runs the lines with --echo, returning the output logged before the input was read past its end */
    private static List<String> outputBeforeReadPast(String... text) {
        List<String> out = new ArrayList<>();
        List<String> seen = new ArrayList<>();
        Runner smt = new Runner();
        smt.smtConfig.solvername = "test";
        smt.smtConfig.echo = true;
        smt.smtConfig.log.clearListeners();
        smt.smtConfig.log.addListener(new Log.IListener() {
            @Override public void logOut(String msg) { out.add(msg); }
            @Override public void logOutNoln(String msg) {}
            @Override public void logOut(IResponse result) { out.add(smt.smtConfig.defaultPrinter.toString(result)); }
            @Override public void logError(String msg) { out.add(msg); }
            @Override public void logError(IResponse.IError result) { out.add(result.errorMsg()); }
            @Override public void logDiag(String msg) { out.add(msg); }
            @Override public void indent(String chars) {}
        });
        Lines lines = new Lines(() -> seen.addAll(out), text);
        smt.run(parser(smt.smtConfig, lines));
        Assert.assertTrue(lines.readPast);
        return seen;
    }

    @Test
    public void aCommandIsRunBeforeTheNextLineIsRead() {
        List<String> seen = outputBeforeReadPast("(echo \"x\")\n");
        Assert.assertTrue(seen.toString(), seen.contains("\"x\""));
    }

    @Test
    public void aCommentLineIsEchoedBeforeTheNextLineIsRead() {
        List<String> seen = outputBeforeReadPast("(echo \"x\")\n", "; c\n");
        Assert.assertTrue(seen.toString(), seen.contains("; c"));
    }
}
