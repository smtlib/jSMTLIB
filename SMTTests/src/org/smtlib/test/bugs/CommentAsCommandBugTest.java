package org.smtlib.test.bugs;

import java.io.StringWriter;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.ICommand;
import org.smtlib.ISource;
import org.smtlib.SMT;
import org.smtlib.command.C_comment;
import org.smtlib.sexpr.Lexer;
import org.smtlib.sexpr.Parser;

/**
 * Pins down issue #42 point 1: comment-forwarding to the solver
 * ({@code solver.comment(...)}) used to happen for only 5 of 32 command classes
 * ({@code C_get_info}, {@code C_get_option}, {@code C_set_info}, {@code C_set_logic},
 * {@code C_set_option}), via a {@code prefixText} field each of those five checked in its own
 * {@code execute()} -- with no stated rule for why those five and not the other 27.
 * <p>
 * Fixed by forwarding the comments before each command as a {@link C_comment}: originally the
 * parser made one from the comment text before a command; since #92 the comments are the leading
 * white space and comments of the command's first token, and the command-line tool makes the
 * {@code C_comment} from them ({@code Lexer.commentsBefore}). A comment between a command's
 * arguments, or on the same line after the command before, is not forwarded.
 * <p>
 * See <a href="https://github.com/smtlib/jSMTLIB/issues/42">issue #42</a>.
 * <p>
 * Most of this bug's observable behavior (a comment before a command being forwarded/echoed,
 * a mid-argument comment being ignored, a real multi-line comment echoing back verbatim, and
 * plain whitespace not becoming a spurious comment) is now covered by
 * {@code tests/bugs/comment_as_command.tst} (using {@code --echo} via its
 * {@code "; OPTIONS:"} directive).
 * <p>
 * The tests remaining here check which comments are forwarded, including those at the end of a
 * script (which the command-line tool does not forward, since it stops at the end of input), and
 * the printing of a {@code C_comment}.
 */
public class CommentAsCommandBugTest {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private Parser parserFor(String text) {
        SMT.Configuration config = new SMT.Configuration();
        ISource source = config.smtFactory.createSource(text, null);
        return new Parser(config, source);
    }

    /** The comments forwarded before the next token after the given text */
    private String commentsBefore(String text) throws Exception {
        Parser p = parserFor(text);
        while (p.peekToken().pos().charStart() < text.indexOf('!')) p.getToken();
        return Lexer.commentsBefore(p.peekToken());
    }

    @Test
    public void commentsOnTheirOwnLinesAreForwarded() throws Exception {
        Assert.assertEquals("; one\n  ; two\n", commentsBefore("(a) ; same line\n; one\n  ; two\n!"));
        Assert.assertEquals("; first\n", commentsBefore("; first\n!"));
        Assert.assertEquals("  ; first\n", commentsBefore("  ; first\n!"));
        Assert.assertNull(commentsBefore("(a) ; same line\n  \n!"));
        Assert.assertNull(commentsBefore("(a)\n\n  !"));
        Assert.assertNull(commentsBefore("(a)  !"));
    }

    @Test
    public void commentsAfterACommandsTrailingTriviaAreForwarded() throws Exception {
        Parser p = parserFor("(check-sat) ; same line\n; one\n(exit)");
        Assert.assertTrue(p.parseCommand() instanceof ICommand.Icheck_sat);
        Assert.assertEquals("; one\n", Lexer.commentsBefore(p.peekToken()));
    }

    @Test
    public void trailingCommentAtEndOfScriptPrintsWithANewline() throws Exception {
        Parser p = parserFor("(exit)\n; trailing, nothing follows");
        Assert.assertTrue(p.parseCommand() instanceof ICommand.Iexit);
        Assert.assertNull("a comment is not parsed as a command", p.parseCommand());
        Assert.assertTrue(p.isEOD());
        String text = Lexer.commentsBefore(p.peekToken());
        Assert.assertEquals("; trailing, nothing follows", text);

        // The source text has no trailing newline after "follows" -- write() must still
        // guarantee one, since whatever might print right after this comment must never risk
        // landing on the same line and being silently swallowed by it.
        StringWriter sw = new StringWriter();
        org.smtlib.sexpr.Printer.write(new SMT.Configuration(), sw, new C_comment(text));
        Assert.assertTrue("a printed comment must always end with a newline, got: " + sw,
                sw.toString().endsWith("\n"));
    }

    @Test
    public void commentTextGetsALeadingSemicolonAndAFinalNewline() {
        Assert.assertEquals(";note\n", new C_comment("note").text());
        Assert.assertEquals(";\n", new C_comment("").text());
        Assert.assertEquals("  ; x\n", new C_comment("  ; x").text());
        Assert.assertEquals("; x\n", new C_comment("; x\n").text());
        Assert.assertEquals("\n  ; x\n", new C_comment("\n  ; x\n").text());
        Assert.assertEquals("; x\r\n", new C_comment("; x\r\n").text());
    }

    @Test
    public void laterCommentLinesGetThePreviousLinesPrefix() {
        Assert.assertEquals(";one\n;two\n", new C_comment("one\ntwo").text());
        Assert.assertEquals("  ;; one\n  ;two\n  ; three\n", new C_comment("  ;; one\ntwo\n  ; three").text());
        // a blank line is left as it is, and the prefix is the last non-blank line's
        Assert.assertEquals(" ; a\n\n ; b\r\n ;c\n", new C_comment(" ; a\n\n b\r\nc").text());
    }

    @Test
    public void programmaticallyConstructedMultiLineCommentGetsASemicolonOnEveryLine() throws Exception {
        // A comment built directly via the public constructor (not parsed) might have an
        // embedded newline with no leading ';' on the continuation line -- printing that
        // verbatim would silently end the comment early and let the continuation be
        // re-parsed as code, so write() must add one. It also has no trailing newline at all
        // here -- write() must add that too (see the trailing-comment case above for why).
        C_comment comment = new C_comment("line one\nline two");

        StringWriter sw = new StringWriter();
        org.smtlib.sexpr.Printer.write(new SMT.Configuration(), sw, comment);
        Assert.assertEquals(";line one\n;line two\n", sw.toString());
    }
}
