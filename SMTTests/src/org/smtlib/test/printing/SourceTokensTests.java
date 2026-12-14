package org.smtlib.test.printing;

import java.io.IOException;
import java.io.StringWriter;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.List;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.INode;
import org.smtlib.IPos;
import org.smtlib.IVisitor;
import org.smtlib.SMT;
import org.smtlib.command.C_assert;
import org.smtlib.command.C_comment;
import org.smtlib.sexpr.ErrorCommand;
import org.smtlib.sexpr.ILexToken;
import org.smtlib.sexpr.Parser;
import org.smtlib.sexpr.Printer;
import org.smtlib.sexpr.SourcePrinter;

/** Tokens kept with their leading white space and comments, owned by the parse tree, and reprinted (#92) */
public class SourceTokensTests {

    private static SMT.Configuration config(boolean sourceTokens) {
        SMT.Configuration config = new SMT().smtConfig;
        config.sourceTokens = sourceTokens;
        return config;
    }

    private static ICommand parseOne(SMT.Configuration config, String text) throws Exception {
        SourceTokens.Parsed p = SourceTokens.parse(config, text);
        Assert.assertFalse("parse error in " + text, p.hasError());
        Assert.assertEquals(1, p.commands().size());
        return p.commands().get(0);
    }

    /** "text|trivia" for each element: a token's source text and leading trivia, a node's printed source */
    private static List<String> elements(IPos.IPosable node) {
        List<String> list = new ArrayList<>();
        for (Object o : node.sourceElements()) {
            if (o instanceof ILexToken t) list.add(t.sourceText() + "|" + t.leadingTrivia());
            else list.add("node " + SourcePrinter.write(new SMT().smtConfig, (INode) o));
        }
        return list;
    }

    @Test
    public void tokensKeepTheirLeadingTrivia() throws Exception {
        String text = "  ; c\n(assert   x) ; t\n";
        Parser p = new Parser(config(true), config(true).smtFactory.createSource(text, null));
        List<String> seen = new ArrayList<>();
        ILexToken t;
        do {
            t = p.getToken();
            seen.add(t.sourceText() + "|" + t.leadingTrivia());
        } while (!t.isEOD());
        Assert.assertEquals(List.of("(|  ; c\n", "assert|", "x|   ", ")|", "| ; t\n"), seen);
    }

    @Test
    public void withoutSourceTokensTriviaIsKeptButNodesOwnNothing() throws Exception {
        SMT.Configuration config = config(false);
        Parser p = new Parser(config, config.smtFactory.createSource("  ; c\n(assert   x)", null));
        ILexToken t = p.getToken();
        Assert.assertEquals("  ; c\n", t.leadingTrivia());
        ICommand c = parseOne(config, "(assert (and x y))");
        Assert.assertNull(((IPos.IPosable) c).sourceElements());
        Assert.assertEquals(Printer.write(config, c), SourcePrinter.write(config, c));
    }

    @Test
    public void nodesOwnTheirTokensAndChildren() throws Exception {
        ICommand c = parseOne(config(true), "(assert (and x (! y :named n)))");
        Assert.assertEquals(List.of("(|", "assert|", "node (and x (! y :named n))", ")|"), elements((IPos.IPosable) c));
        IExpr.IFcnExpr and = (IExpr.IFcnExpr) ((C_assert) c).expr();
        Assert.assertEquals(List.of("(| ", "and|", "x| ", "node (! y :named n)", ")|"), elements(and));
        IExpr.IAttributedExpr named = (IExpr.IAttributedExpr) and.args().get(1);
        Assert.assertEquals(List.of("(| ", "!|", "y| ", "node :named n", ")|"), elements(named));
    }

    @Test
    public void tokensOfPlainListsBelongToTheEnclosingNode() throws Exception {
        ICommand c = parseOne(config(true), "(declare-fun f (Int Int) Bool)");
        Assert.assertEquals(List.of("(|", "declare-fun|", "f| ", "(| ", "node Int", "node Int", ")|", "node Bool", ")|"),
                elements((IPos.IPosable) c));
    }

    @Test
    public void parsedTreeReprintsExactly() throws Exception {
        String text = "; head\n(assert  (and  x ; c\n   y))  ; tail\n(check-sat)\n; end\n";
        SMT.Configuration config = config(true);
        SourceTokens.Parsed p = SourceTokens.parse(config, text);
        Assert.assertFalse(p.hasError());
        Assert.assertEquals(text, SourceTokens.reprint(config, p));
    }

    @Test
    public void parsedNodeAloneOmitsItsLeadingTrivia() throws Exception {
        ICommand c = parseOne(config(true), "  (assert  (and  x ; c\n   y))");
        Assert.assertEquals("(assert  (and  x ; c\n   y))", SourcePrinter.write(config(true), c));
        Assert.assertEquals("(and  x ; c\n   y)", SourcePrinter.write(config(true), ((C_assert) c).expr()));
    }

    @Test
    public void parsedChildOfACodeBuiltNodeKeepsItsInnerText() throws Exception {
        SMT.Configuration config = config(true);
        ICommand c = parseOne(config, "(assert  (and  x ; c\n   y))");
        C_assert built = new C_assert(((C_assert) c).expr());
        Assert.assertEquals("(assert (and  x ; c\n   y))", SourcePrinter.write(config, built));
        Assert.assertEquals("(assert (and x y))", Printer.write(config, built));
    }

    @Test
    public void commentIsTriviaAndACodeBuiltOneIsPrinted() throws Exception {
        SMT.Configuration config = config(true);
        ICommand c = parseOne(config, "; a comment\n(check-sat)");
        Assert.assertEquals("(check-sat)", SourcePrinter.write(config, c));
        C_comment built = new C_comment("; built");
        Assert.assertEquals(Printer.write(config, built), SourcePrinter.write(config, built));
    }

    @Test
    public void sourcePrinterOverridesEveryVisitMethod() throws Exception {
        for (Method m : Printer.class.getDeclaredMethods()) {
            if (!m.getName().equals("visit") || m.getReturnType() != Void.class) continue;
            try {
                SourcePrinter.class.getDeclaredMethod("visit", m.getParameterTypes());
            } catch (NoSuchMethodException e) {
                Assert.fail("SourcePrinter does not override visit(" + m.getParameterTypes()[0].getName() + ")");
            }
        }
    }

    @Test
    public void tokenWithoutSourceIsReported() throws Exception {
        StringWriter w = new StringWriter();
        ILexToken t = new ILexToken() {
            @Override public IPos pos() { return new org.smtlib.impl.Pos(0, 1, null); }
            @Override public String kind() { return "symbol"; }
            @Override public boolean isError() { return false; }
        };
        try {
            new SourcePrinter(config(true), w).printToken(t);
            Assert.fail();
        } catch (IVisitor.VisitorException e) {
            Assert.assertTrue(e.getMessage(), e.getMessage().startsWith("A token without source"));
        }
    }

    /** Each call of parseCommand: the source text of its ErrorCommand (or "-") and of its command (or "-") */
    private static List<String> calls(SMT.Configuration config, String text) throws Exception {
        config.log.clearListeners();
        Parser p = new Parser(config, config.smtFactory.createSource(text, null));
        List<String> calls = new ArrayList<>();
        while (true) {
            ICommand c = p.parseCommand();
            ErrorCommand e = p.errorCommand();
            if (c == null && e == null && p.isEOD()) break;
            calls.add((e == null ? "-" : SourcePrinter.write(config, e)) + " | " + (c == null ? "-" : SourcePrinter.write(config, c)));
        }
        return calls;
    }

    @Test
    public void failedCommandIsAnErrorCommand() throws Exception {
        Assert.assertEquals(List.of("(assert (f x) junk) | -", "- | (check-sat)"),
                calls(config(true), "(assert (f x) junk) (check-sat)"));
        Assert.assertEquals(List.of("(frob 1 (2)) | -", "- | (check-sat)"),
                calls(config(true), "(frob 1 (2)) (check-sat)"));
    }

    @Test
    public void strayTokensAreAnErrorCommand() throws Exception {
        Assert.assertEquals(List.of("foo ; c\n  bar | -", "- | (check-sat)"),
                calls(config(true), "foo ; c\n  bar (check-sat)"));
    }

    @Test
    public void unterminatedCommandIsAnErrorCommandWithoutTheEnd() throws Exception {
        String text = "(assert (and x  ; c\n";
        Assert.assertEquals(List.of("(assert (and x | -"), calls(config(true), text));
        SourceTokens.Parsed p = SourceTokens.parse(config(true), text);
        Assert.assertEquals(text, SourceTokens.reprint(config(true), p));
    }

    @Test
    public void abortedInputPrecedesTheNextCommand() throws Exception {
        String text = "(push\n\u0018\n(push 1)";
        Assert.assertEquals(List.of("(push\n\u0018 | (push 1)"), calls(config(true), text));
    }

    @Test
    public void noErrorCommandWithoutSourceTokens() throws Exception {
        Assert.assertEquals(List.of("- | -", "- | (check-sat)"), calls(config(false), "(assert (f x) junk) (check-sat)"));
    }

    @Test
    public void errorCommandHasNoCanonicalFormAndDoesNotExecute() throws Exception {
        SMT.Configuration config = config(true);
        Parser p = new Parser(config, config.smtFactory.createSource("(assert junk junk)", null));
        config.log.clearListeners();
        Assert.assertNull(p.parseCommand());
        ErrorCommand e = p.errorCommand();
        Assert.assertTrue(Printer.write(config, e), Printer.write(config, e).equals("(:error \"Input that did not parse has no canonical form\")"));
        Assert.assertTrue(e.execute(new org.smtlib.solvers.Solver_test(config, (String) null)).isError());
        Assert.assertEquals("(assert junk junk)", e.toString());
    }

    /** Printer's text for a node it cannot print reparses as one error, and the commands around it
     *  are unaffected, even when the message holds quotes and an unbalanced parenthesis (#116) */
    @Test
    public void unprintableCommandReparsesAsOneError() throws Exception {
        SMT.Configuration config = config(true);
        SourceTokens.Parsed parsed = SourceTokens.parse(config, "(set-logic ALL) (assert junk junk) (check-sat)");
        List<ICommand> commands = new ArrayList<>(parsed.commands());
        Assert.assertTrue(commands.get(1) instanceof ErrorCommand);
        IExpr.IFactory f = config.exprFactory;
        commands.add(2, new C_assert(f.fcn(f.symbol("not"), f.error("a \"b\" (c"))));
        StringBuilder text = new StringBuilder();
        for (ICommand c : commands) text.append(Printer.write(config, c)).append('\n');
        Assert.assertEquals(List.of(
                "- | (set-logic ALL)",
                "(:error \"Input that did not parse has no canonical form\") | -",
                "(:error \"An error node has no SMT-LIB text: a \"\"b\"\" (c\") | -",
                "- | (check-sat)"),
                calls(config, text.toString()));
    }

    @Test
    public void invalidCharacterTokenSpansItsTextButReportsTheCharacter() throws Exception {
        SMT.Configuration config = config(true);
        Parser p = new Parser(config, config.smtFactory.createSource(" \"a\u0001b\"", null));
        ILexToken t = p.getToken();
        Assert.assertTrue(t.isError());
        Assert.assertEquals("\"a\u0001b\"| ", t.sourceText() + "|" + t.leadingTrivia());
        Assert.assertEquals(3, t.errorPos().charStart());
        Assert.assertEquals(4, t.errorPos().charEnd());
    }

    /** Prints the commands of text with the given trivia, from the first token's leading trivia on */
    private static String print(String text, SourcePrinter.Trivia trivia) throws Exception {
        SMT.Configuration config = config(true);
        StringWriter w = new StringWriter();
        for (ICommand c : SourceTokens.parse(config, text).commands()) new SourcePrinter(config, w, true, trivia).print(c);
        return w.toString();
    }

    @Test
    public void triviaOptionsKeepTheSourceSpelling() throws Exception {
        String text = "; head\n(assert  ( and  |x| ; c\n   #x0A  ) )";
        Assert.assertEquals(text, print(text, SourcePrinter.Trivia.ALL));
        Assert.assertEquals("; head\n(assert (and |x| ; c\n#x0A))", print(text, SourcePrinter.Trivia.COMMENTS));
        Assert.assertEquals("(assert (and |x| #x0A))", print(text, SourcePrinter.Trivia.NONE));
        ICommand c = parseOne(config(true), text);
        Assert.assertEquals("(assert (and |x| #x0A))", SourcePrinter.write(config(true), c, SourcePrinter.Trivia.NONE));
    }

    @Test
    public void triviaOptionsPassToChildPrinters() throws Exception {
        SMT.Configuration config = config(true);
        StringWriter w = new StringWriter();
        Printer p = new SourcePrinter(config, new StringWriter(), false, SourcePrinter.Trivia.NONE).newPrinter(w);
        parseOne(config, "(assert  (and  x  y))").accept(p);
        Assert.assertEquals("(assert (and x y))", w.toString());
    }

    @Test
    public void commentCommandPrintsItsLeadingTriviaAfterSource() throws Exception {
        SMT.Configuration config = config(true);
        String text = "(check-sat) ; same\n\n; one\n";
        ICommand c = parseOne(config, text);
        C_comment comment = new C_comment("; one\n");
        int end = text.length();
        comment.setPos(new org.smtlib.sexpr.Lexer.TokenPos(c.pos().charEnd(), end - 6, end, c.pos().source()));
        StringWriter w = new StringWriter();
        SourcePrinter sp = new SourcePrinter(config, w);
        sp.print(c);
        sp.print(comment);
        Assert.assertEquals(text, w.toString());
        Assert.assertEquals("; one\n", SourcePrinter.write(config, comment));
    }

    /** "text|trailing trivia" for each command of text, error commands included */
    private static List<String> trailing(String text) throws Exception {
        SMT.Configuration config = config(true);
        List<String> list = new ArrayList<>();
        for (ICommand c : SourceTokens.parse(config, text).commands()) {
            list.add(SourcePrinter.write(config, c) + "|" + c.trailingTrivia());
        }
        return list;
    }

    @Test
    public void commandsKeepTheRestOfTheirLineAsTrailingTrivia() throws Exception {
        Assert.assertEquals(List.of("(check-sat)| ; same\n", "(push 1)|  ", "(pop 1)|\n", "(exit)|"),
                trailing("(check-sat) ; same\n\n; lead\n(push 1)  (pop 1)\n(exit)"));
        Assert.assertEquals(List.of("(check-sat)|\r\n", "(exit)|\r\n"), trailing("(check-sat)\r\n(exit)\r\n"));
        Assert.assertEquals(List.of("(exit)| ; end"), trailing("(exit) ; end"));
        Assert.assertEquals(List.of("(exit)|\n"), trailing("(exit)\n; tail\n"));
        Assert.assertEquals(List.of("(assert x y)| ; c\n", "(exit)|"), trailing("(assert x y) ; c\n(exit)"));
        // a vertical tab is not white space: it ends the trailing trivia
        Assert.assertEquals(List.of("(check-sat)| ", "(exit)|"), trailing("(check-sat) \u000B\n(exit)"));
    }

    @Test
    public void codeBuiltCommandHasNoTrailingTrivia() {
        Assert.assertNull(new org.smtlib.command.C_check_sat().trailingTrivia());
    }

    @Test
    public void outerTriviaIncludesTheTrailingTrivia() throws Exception {
        SMT.Configuration config = config(true);
        String text = "  ; lead\n(check-sat) ; c\n";
        ICommand c = parseOne(config, text);
        StringWriter w = new StringWriter();
        new SourcePrinter(config, w, true).print(c);
        Assert.assertEquals(text, w.toString());
        Assert.assertEquals("(check-sat)", SourcePrinter.write(config, c));
        Assert.assertEquals("; lead\n(check-sat) ; c\n", print(text, SourcePrinter.Trivia.COMMENTS));
        Assert.assertEquals("(check-sat)", print(text, SourcePrinter.Trivia.NONE));
    }

    /** Input that fails to be read past its first line */
    private static java.io.InputStream oneLine(String line) {
        return new java.io.InputStream() {
            private final byte[] bytes = line.getBytes(java.nio.charset.StandardCharsets.UTF_8);
            private int next = 0;
            @Override public int read() throws IOException {
                if (next < bytes.length) return bytes[next++];
                throw new IOException("read past line 1");
            }
            @Override public int read(byte[] b, int off, int len) throws IOException {
                if (next >= bytes.length) throw new IOException("read past line 1");
                int n = Math.min(len, bytes.length - next);
                System.arraycopy(bytes, next, b, off, n);
                next += n;
                return n;
            }
        };
    }

    @Test
    public void trailingTriviaDoesNotReadPastTheLine() throws Exception {
        SMT.Configuration config = config(true);
        config.log.clearListeners();
        Parser p = new Parser(config, config.smtFactory.createSource(config, oneLine("(check-sat) ; c\n"), "stdin"));
        ICommand c = p.parseCommand();
        Assert.assertNotNull(c);
        Assert.assertEquals(" ; c\n", c.trailingTrivia());
    }
}
