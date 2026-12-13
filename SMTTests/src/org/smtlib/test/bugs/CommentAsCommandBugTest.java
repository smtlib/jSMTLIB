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
import org.smtlib.sexpr.Parser;

/**
 * Pins down issue #42 point 1: comment-forwarding to the solver
 * ({@code solver.comment(...)}) used to happen for only 5 of 32 command classes
 * ({@code C_get_info}, {@code C_get_option}, {@code C_set_info}, {@code C_set_logic},
 * {@code C_set_option}), via a {@code prefixText} field each of those five checked in its own
 * {@code execute()} -- with no stated rule for why those five and not the other 27.
 * <p>
 * Fixed by forwarding each comment on its own line as a {@link C_comment}, which the parser
 * returns as a command. A comment between a command's arguments, or on the same line after the
 * command before, is trivia and is not forwarded.
 * <p>
 * See <a href="https://github.com/smtlib/jSMTLIB/issues/42">issue #42</a>.
 * <p>
 * Most of this bug's observable behavior (a comment before a command being forwarded/echoed,
 * a mid-argument comment being ignored, a real multi-line comment echoing back verbatim, and
 * plain whitespace not becoming a spurious comment) is now covered by
 * {@code tests/bugs/comment_as_command.tst} (using {@code --echo} via its
 * {@code "; OPTIONS:"} directive).
 * <p>
 * The tests remaining here check which comments become commands, including those at the end of a
 * script (which are the end of input's trivia, so not forwarded), and
 * the printing of a {@code C_comment}.
 */
public class CommentAsCommandBugTest {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private Parser parserFor(String text) {
        SMT.Configuration config = new SMT.Configuration();
        ISource source = config.smtFactory.createSource(text, null);
        return new Parser(config, source);
    }

    /** The text of each C_comment the parser returns for the given text */
    private java.util.List<String> comments(String text) throws Exception {
        Parser p = parserFor(text);
        p.smt().log.clearListeners();
        java.util.List<String> list = new java.util.ArrayList<>();
        ICommand c;
        while ((c = p.parseCommand()) != null) {
            if (c instanceof ICommand.Icomment comment) list.add(comment.text());
        }
        return list;
    }

    @Test
    public void commentsOnTheirOwnLinesAreCommands() throws Exception {
        Assert.assertEquals(java.util.List.of("; one\n", "  ; two\n"), comments("(push 1) ; same line\n; one\n  ; two\n(pop 1)"));
        Assert.assertEquals(java.util.List.of("; first\n"), comments("; first\n(pop 1)"));
        Assert.assertEquals(java.util.List.of("  ; first\n"), comments("  ; first\n(pop 1)"));
        Assert.assertEquals(java.util.List.of(), comments("(push 1) ; same line\n  \n(pop 1)"));
        Assert.assertEquals(java.util.List.of(), comments("(push 1)\n\n  (pop 1)"));
        Assert.assertEquals(java.util.List.of(), comments("(push 1)  (pop 1)"));
    }

    @Test
    public void commentsAfterACommandsTrailingTriviaAreCommands() throws Exception {
        Parser p = parserFor("(check-sat) ; same line\n; one\n(exit)");
        Assert.assertTrue(p.parseCommand() instanceof ICommand.Icheck_sat);
        Assert.assertEquals("; one\n", ((ICommand.Icomment) p.parseCommand()).text());
    }

    @Test
    public void trailingCommentAtEndOfScriptPrintsWithANewline() throws Exception {
        Parser p = parserFor("(exit)\n; trailing, nothing follows");
        Assert.assertTrue(p.parseCommand() instanceof ICommand.Iexit);
        // a comment after the last command is a command too: it is read without looking ahead
        ICommand comment = p.parseCommand();
        Assert.assertTrue(comment instanceof ICommand.Icomment);
        Assert.assertNull(p.parseCommand());
        String text = ((ICommand.Icomment) comment).text().strip();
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
