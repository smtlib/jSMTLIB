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

    /** "text|trivia" for each of the node's own tokens */
    private static List<String> elements(IPos.IPosable node) {
        List<String> list = new ArrayList<>();
        for (ILexToken t : node.sourceTokens()) list.add(t.sourceText() + "|" + t.leadingTrivia());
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
        Assert.assertNull(((IPos.IPosable) c).sourceTokens());
        Assert.assertEquals(Printer.write(config, c), SourcePrinter.write(config, c));
    }

    @Test
    public void nodesOwnTheTokensNoChildHolds() throws Exception {
        ICommand c = parseOne(config(true), "(assert (and x (! y :named n)))");
        Assert.assertEquals(List.of("(|", "assert|", ")|"), elements((IPos.IPosable) c));
        IExpr.IFcnExpr and = (IExpr.IFcnExpr) ((C_assert) c).expr();
        Assert.assertEquals(List.of("(| ", "and|", "x| ", ")|"), elements(and));
        IExpr.IAttributedExpr named = (IExpr.IAttributedExpr) and.args().get(1);
        Assert.assertEquals(List.of("(| ", "!|", "y| ", ")|"), elements(named));
    }

    /** An edited tree prints its new children; the rest keeps its source text and comments */
    @Test
    public void anEditedTreePrintsItsNewChildren() throws Exception {
        SMT.Configuration config = config(true);
        String text = "(assert (and  x ; c\n   (f y)\n ))";
        IExpr.IFactory f = config.exprFactory;

        C_assert c1 = (C_assert) parseOne(config, text);
        ((IExpr.IFcnExpr) c1.expr()).args().set(0, f.symbol("z"));
        Assert.assertEquals("(assert (and z ; c\n   (f y)\n ))", SourcePrinter.write(config, c1));

        // a replaced child's leading trivia (here a comment) goes with it (see replacing)
        C_assert c = (C_assert) parseOne(config, text);
        IExpr.IFcnExpr and2 = (IExpr.IFcnExpr) c.expr();
        and2.args().set(1, f.fcn(f.symbol("g"), f.numeral(1), f.numeral(2)));
        Assert.assertEquals("(assert (and  x (g 1 2)\n ))", SourcePrinter.write(config, c));

        // a parsed node moved into a node built in code prints without its own leading trivia
        C_assert c3 = (C_assert) parseOne(config, text);
        IExpr.IFcnExpr and3 = (IExpr.IFcnExpr) c3.expr();
        IExpr built = f.fcn(f.symbol("or"), and3.args().get(1), f.symbol("w"));
        and3.args().set(1, built);
        Assert.assertEquals("(assert (and  x (or (f y) w)\n ))", SourcePrinter.write(config, c3));

        // more arguments than the source had
        C_assert c4 = (C_assert) parseOne(config, text);
        IExpr.IFcnExpr and4 = (IExpr.IFcnExpr) c4.expr();
        and4.args().add(f.symbol("v"));
        Assert.assertEquals("(assert (and  x ; c\n   (f y) v\n ))", SourcePrinter.write(config, c4));

        // fewer
        C_assert c5 = (C_assert) parseOne(config, text);
        ((IExpr.IFcnExpr) c5.expr()).args().remove(1);
        Assert.assertEquals("(assert (and  x\n ))", SourcePrinter.write(config, c5));
    }

    /** SourcePrinter.replacing gives a replacement the leading white space and comments of what it replaces */
    @Test
    public void replacingGivesTheReplacedLeadingTrivia() throws Exception {
        SMT.Configuration config = config(true);
        IExpr.IFactory f = config.exprFactory;
        String text = "(assert (and x\n  ; about f\n  (f y)   z))";

        // a node replaced by a token, and by a node built in code
        C_assert c = (C_assert) parseOne(config, text);
        List<IExpr> args = ((IExpr.IFcnExpr) c.expr()).args();
        args.set(1, SourcePrinter.replacing(args.get(1), f.symbol("w")));
        Assert.assertEquals("(assert (and x\n  ; about f\n  w   z))", SourcePrinter.write(config, c));
        String laidOut = SourcePrinter.write(config, c, SourcePrinter.Trivia.COMMENTS, 10);
        Assert.assertTrue(laidOut, laidOut.contains("; about f\n") && laidOut.contains("w") && !laidOut.contains("(f y)"));
        c = (C_assert) parseOne(config, text);
        args = ((IExpr.IFcnExpr) c.expr()).args();
        args.set(1, SourcePrinter.replacing(args.get(1), f.fcn(f.symbol("g"), f.symbol("w"))));
        Assert.assertEquals("(assert (and x\n  ; about f\n  (g w)   z))", SourcePrinter.write(config, c));

        // a token replaced
        c = (C_assert) parseOne(config, text);
        args = ((IExpr.IFcnExpr) c.expr()).args();
        args.set(2, SourcePrinter.replacing(args.get(2), f.symbol("v")));
        Assert.assertEquals("(assert (and x\n  ; about f\n  (f y)   v))", SourcePrinter.write(config, c));

        // a parsed node moved there prints with the given trivia instead of its own
        c = (C_assert) parseOne(config, text);
        args = ((IExpr.IFcnExpr) c.expr()).args();
        args.set(1, SourcePrinter.replacing(args.get(1), args.remove(2)));
        Assert.assertEquals("(assert (and x\n  ; about f\n  z))", SourcePrinter.write(config, c));

        // a replacement of a replacement keeps the first one's
        c = (C_assert) parseOne(config, text);
        args = ((IExpr.IFcnExpr) c.expr()).args();
        args.set(1, SourcePrinter.replacing(args.get(1), f.symbol("w")));
        args.set(1, SourcePrinter.replacing(args.get(1), f.symbol("u")));
        Assert.assertEquals("(assert (and x\n  ; about f\n  u   z))", SourcePrinter.write(config, c));
    }

    /** A nested s-expression (an attribute value) keeps the white space and comments within it */
    @Test
    public void nestedSexprsKeepTheirTrivia() throws Exception {
        SMT.Configuration config = config(true);
        String text = "(assert (! x :a (k (  ; c\n 1 (2)) \"s\")))";
        Assert.assertEquals(text, SourcePrinter.write(config, parseOne(config, text)));
    }

    @Test
    public void tokensOfPlainListsBelongToTheEnclosingNode() throws Exception {
        ICommand c = parseOne(config(true), "(declare-fun f (Int Int) Bool)");
        Assert.assertEquals(List.of("(|", "declare-fun|", "f| ", "(| ", ")|", ")|"),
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
    public void parsedCommentPrintsItsSourceAndACodeBuiltOnePrintsCanonically() throws Exception {
        SMT.Configuration config = config(true);
        List<ICommand> commands = SourceTokens.parse(config, "  ; a comment\n(check-sat)").commands();
        Assert.assertEquals("; a comment", SourcePrinter.write(config, commands.get(0)));
        Assert.assertEquals("(check-sat)", SourcePrinter.write(config, commands.get(1)));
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

    /** The source text of each command parseCommand returns until it returns null, an ErrorCommand's marked "error: " */
    private static List<String> calls(SMT.Configuration config, String text) throws Exception {
        config.log.clearListeners();
        Parser p = new Parser(config, config.smtFactory.createSource(text, null));
        List<String> calls = new ArrayList<>();
        ICommand c;
        while ((c = p.parseCommand()) != null) {
            calls.add((c instanceof ErrorCommand ? "error: " : "") + SourcePrinter.write(config, c));
        }
        Assert.assertTrue(p.isEOD());
        return calls;
    }

    @Test
    public void failedCommandIsAnErrorCommand() throws Exception {
        Assert.assertEquals(List.of("error: (assert (f x) junk)", "(check-sat)"),
                calls(config(true), "(assert (f x) junk) (check-sat)"));
        Assert.assertEquals(List.of("error: (frob 1 (2))", "(check-sat)"),
                calls(config(true), "(frob 1 (2)) (check-sat)"));
    }

    @Test
    public void strayTokensAreAnErrorCommand() throws Exception {
        Assert.assertEquals(List.of("error: foo ; c\n  bar", "(check-sat)"),
                calls(config(true), "foo ; c\n  bar (check-sat)"));
    }

    @Test
    public void unterminatedCommandIsAnErrorCommandWithoutTheEnd() throws Exception {
        String text = "(assert (and x  ; c\n";
        Assert.assertEquals(List.of("error: (assert (and x"), calls(config(true), text));
        SourceTokens.Parsed p = SourceTokens.parse(config(true), text);
        Assert.assertEquals(text, SourceTokens.reprint(config(true), p));
    }

    /** A comment on its own line is a C_comment; one after a command on its line is that command's trailing trivia */
    @Test
    public void ownLineCommentIsACommand() throws Exception {
        String text = "; a\n\n  ; b\n(push 1) ; c\n(pop 1)\n; d\n";
        for (boolean tokens : new boolean[] { true, false }) {
            Assert.assertEquals(List.of("; a", "; b", "(push 1)", "(pop 1)", "; d"), calls(config(tokens), text));
        }
        SMT.Configuration config = config(true);
        config.log.clearListeners();
        Parser p = new Parser(config, config.smtFactory.createSource(text, null));
        p.parseCommand();
        ICommand.Icomment b = (ICommand.Icomment) p.parseCommand();
        Assert.assertEquals("  ; b\n", b.text());
        Assert.assertEquals("\n", ((org.smtlib.impl.Command) b).trailingTrivia());
        Assert.assertEquals(" ; c\n", p.parseCommand().trailingTrivia());
        SourceTokens.Parsed parsed = SourceTokens.parse(config(true), text);
        Assert.assertEquals(text, SourceTokens.reprint(config(true), parsed));
    }

    /** A comment within a command is trivia */
    @Test
    public void commentWithinACommandIsTrivia() throws Exception {
        Assert.assertEquals(List.of("(assert ; a\n true)"), calls(config(true), "(assert ; a\n true)"));
    }

    @Test
    public void errorCommandWithoutSourceTokensHoldsItsTokens() throws Exception {
        Assert.assertEquals(List.of("error: (assert (f x) junk)", "(check-sat)"), calls(config(false), "(assert (f x) junk) (check-sat)"));
        SMT.Configuration config = config(false);
        config.log.clearListeners();
        Parser p = new Parser(config, config.smtFactory.createSource("(assert (f x) junk)", null));
        Assert.assertTrue(((ErrorCommand) p.parseCommand()).elements().stream().allMatch(e -> e instanceof org.smtlib.sexpr.ILexToken));
    }

    @Test
    public void errorCommandHasNoCanonicalFormAndDoesNotExecute() throws Exception {
        SMT.Configuration config = config(true);
        Parser p = new Parser(config, config.smtFactory.createSource("(assert junk junk)", null));
        config.log.clearListeners();
        ErrorCommand e = (ErrorCommand) p.parseCommand();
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
                "(set-logic ALL)",
                "error: (:error \"Input that did not parse has no canonical form\")",
                "error: (:error \"An error node has no SMT-LIB text: a \"\"b\"\" (c\")",
                "(check-sat)"),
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
        // laid out: a comment inside a list breaks it; with outer trivia, the command ends its line
        Assert.assertEquals("; head\n(assert\n  (and |x| ; c\n    #x0A))\n", print(text, SourcePrinter.Trivia.COMMENTS));
        Assert.assertEquals("(assert (and |x| #x0A))\n", print(text, SourcePrinter.Trivia.NOTRIVIA));
        ICommand c = parseOne(config(true), text.substring(text.indexOf('\n') + 1));
        Assert.assertEquals("(assert (and |x| #x0A))", SourcePrinter.write(config(true), c, SourcePrinter.Trivia.NOTRIVIA));
    }

    @Test
    public void triviaOptionsPassToChildPrinters() throws Exception {
        SMT.Configuration config = config(true);
        StringWriter w = new StringWriter();
        Printer p = new SourcePrinter(config, new StringWriter(), false, SourcePrinter.Trivia.NOTRIVIA).newPrinter(w);
        parseOne(config, "(assert  (and  x  y))").accept(p);
        Assert.assertEquals("(assert (and x y))", w.toString());
    }

    @Test
    public void commentCommandPrintsItsLeadingTriviaAfterSource() throws Exception {
        SMT.Configuration config = config(true);
        String text = "(check-sat) ; same\n\n; one\n";
        List<ICommand> parsed = SourceTokens.parse(config, text).commands();
        Assert.assertEquals(2, parsed.size());
        ICommand c = parsed.get(0);
        ICommand comment = parsed.get(1);
        StringWriter w = new StringWriter();
        SourcePrinter sp = new SourcePrinter(config, w, true);
        sp.print(c);
        sp.print(comment);
        Assert.assertEquals(text, w.toString());
        // its line break is its trailing trivia
        Assert.assertEquals("; one", SourcePrinter.write(config, comment));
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
        Assert.assertEquals(List.of("(check-sat)| ; same\n", "; lead|\n", "(push 1)|  ", "(pop 1)|\n", "(exit)|"),
                trailing("(check-sat) ; same\n\n; lead\n(push 1)  (pop 1)\n(exit)"));
        Assert.assertEquals(List.of("(check-sat)|\r\n", "(exit)|\r\n"), trailing("(check-sat)\r\n(exit)\r\n"));
        Assert.assertEquals(List.of("(exit)| ; end"), trailing("(exit) ; end"));
        Assert.assertEquals(List.of("(exit)|\n", "; tail|\n"), trailing("(exit)\n; tail\n"));
        Assert.assertEquals(List.of("(assert x y)| ; c\n", "(exit)|"), trailing("(assert x y) ; c\n(exit)"));
        // a vertical tab is not white space: it ends the trailing trivia
        Assert.assertEquals(List.of("(check-sat)| ", "(exit)|"), trailing("(check-sat) \u000B\n(exit)"));
    }

    @Test
    public void errorCommandsKeepTheRestOfTheirLineAsTrailingTrivia() throws Exception {
        SMT.Configuration config = config(true);
        config.log.clearListeners();
        String text = ")  ; stray\n(push 1)\n(frob 1) ; bad\n\n; lead\n(pop 1) foo (exit)";
        Parser p = new Parser(config, config.smtFactory.createSource(text, null));
        List<String> list = new ArrayList<>();
        ICommand c;
        while ((c = p.parseCommand()) != null) {
            if (c instanceof ErrorCommand e) list.add(SourcePrinter.write(config, e) + "|" + e.trailingTrivia());
        }
        Assert.assertEquals(List.of(")|  ; stray\n", "(frob 1)| ; bad\n", "foo| "), list);
        Assert.assertEquals(") ; stray\n(push 1)\n(frob 1) ; bad\n\n; lead\n(pop 1)\nfoo\n(exit)\n",
                SourcePrinter.format(config, text, SourcePrinter.Trivia.COMMENTS, 80, 2));
    }

    /** "" (not null) when nothing follows a command on its line; a lone \\r ends a line; blanks and comments up to
     *  the line end are kept as they are, whatever they contain */
    @Test
    public void trailingTriviaEdgeCases() throws Exception {
        Assert.assertEquals(List.of("(push 1)|", "(pop 1)|"), trailing("(push 1)(pop 1)"));
        Assert.assertEquals(List.of("(push 1)| ", "(pop 1)| ; c\n"), trailing("(push 1) (pop 1) ; c\n"));
        Assert.assertEquals(List.of("(check-sat)|\r", "(exit)|\r"), trailing("(check-sat)\r(exit)\r"));
        Assert.assertEquals(List.of("(exit)|  \t"), trailing("(exit)  \t"));
        Assert.assertEquals(List.of("(exit)| ; a ; b\n"), trailing("(exit) ; a ; b\n"));
        Assert.assertEquals(List.of("(exit)|\n"), trailing("(exit)\n\n"));
        Assert.assertEquals(List.of("(push 1)|\t; c\r\n", "(pop 1)|"), trailing("(push 1)\t; c\r\n(pop 1)"));
        Assert.assertEquals(List.of("(echo \"a ; b\")| ; c\n"), trailing("(echo \"a ; b\") ; c\n"));
        Assert.assertEquals(List.of("(exit)| ; \u00e9\u4e2d\n"), trailing("(exit) ; \u00e9\u4e2d\n"));
        // a comment on its own line: its line break, if any, is its trailing trivia
        Assert.assertEquals(List.of("; own|\r\n", "(exit)|"), trailing("; own\r\n(exit)"));
        Assert.assertEquals(List.of("; own|"), trailing("; own"));
        Assert.assertEquals(List.of("(check-sat)|\n", "; indented|\n"), trailing("(check-sat)\n  ; indented\n"));
        Assert.assertEquals(List.of(), trailing(""));
    }

    /** Only a command at the top level has trailing trivia: a comment within a command is the command's trivia */
    @Test
    public void nestedCommandsHaveNoTrailingTrivia() throws Exception {
        SMT.Configuration config = config(true);
        config.relax = true;
        config.log.clearListeners();
        Parser p = new Parser(config, config.smtFactory.createSource("(exec ((push 1) ; inner\n(pop 1))) ; outer\n", null));
        ICommand exec = p.parseCommand();
        Assert.assertEquals(" ; outer\n", exec.trailingTrivia());
        for (ICommand c : ((org.smtlib.ext.C_exec) exec).script().commands()) Assert.assertNull(c.trailingTrivia());
    }

    /** trailingTrivia reads the source from the end of the command's position to where its trivia ends */
    @Test
    public void trailingTriviaFollowsThePosition() throws Exception {
        SMT.Configuration config = config(true);
        config.log.clearListeners();
        org.smtlib.ISource source = config.smtFactory.createSource("(check-sat) ; c\n(exit)", null);
        org.smtlib.impl.Command c = (org.smtlib.impl.Command) new Parser(config, source).parseCommand();
        Assert.assertEquals(" ; c\n", c.trailingTrivia());
        // a position ending elsewhere: the text from there
        c.setPos(new org.smtlib.impl.Pos(0, 13, source));
        Assert.assertEquals(" c\n", c.trailingTrivia());
        // a position ending after where the trailing trivia ended: there is none
        c.setPos(new org.smtlib.impl.Pos(0, 20, source));
        Assert.assertNull(c.trailingTrivia());
        // no source, no position, no trailing end
        c.setPos(new org.smtlib.impl.Pos(0, 11, null));
        Assert.assertNull(c.trailingTrivia());
        c.setPos(null);
        Assert.assertNull(c.trailingTrivia());
        c.setPos(new org.smtlib.impl.Pos(0, 11, source));
        c.setTrailingEnd(-1);
        Assert.assertNull(c.trailingTrivia());
        // a built command given a trailing end and a position
        org.smtlib.impl.Command built = new org.smtlib.command.C_check_sat();
        built.setTrailingEnd(16);
        Assert.assertNull(built.trailingTrivia());
        built.setPos(new org.smtlib.impl.Pos(0, 11, source));
        Assert.assertEquals(" ; c\n", built.trailingTrivia());
    }

    @Test
    public void codeBuiltCommandHasNoTrailingTrivia() {
        Assert.assertNull(new org.smtlib.command.C_check_sat().trailingTrivia());
    }

    @Test
    public void outerTriviaIncludesTheTrailingTrivia() throws Exception {
        SMT.Configuration config = config(true);
        String text = "  ; lead\n(check-sat) ; c\n";
        List<ICommand> commands = SourceTokens.parse(config, text).commands();
        StringWriter w = new StringWriter();
        SourcePrinter sp = new SourcePrinter(config, w, true);
        for (ICommand c : commands) sp.print(c);
        Assert.assertEquals(text, w.toString());
        Assert.assertEquals("(check-sat)", SourcePrinter.write(config, commands.get(1)));
        Assert.assertEquals("; lead\n(check-sat) ; c\n", print(text, SourcePrinter.Trivia.COMMENTS));
        Assert.assertEquals("(check-sat)\n", print(text, SourcePrinter.Trivia.NOTRIVIA));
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
