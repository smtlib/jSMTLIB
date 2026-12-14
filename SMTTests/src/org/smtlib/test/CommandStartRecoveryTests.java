package org.smtlib.test;

import java.util.ArrayList;
import java.util.List;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.ICommand;
import org.smtlib.IResponse;
import org.smtlib.Log;
import org.smtlib.SMT;
import org.smtlib.sexpr.ErrorCommand;
import org.smtlib.sexpr.Parser;
import org.smtlib.sexpr.SourcePrinter;

/**
 * With SMT.Configuration.recoverAtCommandStart (set by the LSP), a line inside a command that begins with
 * '(' and a command name starts a new command; the unfinished command is reported once, as not closed (#263).
 */
public class CommandStartRecoveryTests {

    static final String NOT_CLOSED = "This command is not closed before the next command begins";

    /** What parsing the text reports: the commands, the input that is not a command (as "error: text"), and
     *  the errors (as "message @offset"), in order */
    private static List<String> parse(String text, boolean recover) throws Exception {
        SMT.Configuration config = new SMT().smtConfig;
        config.recoverAtCommandStart = recover;
        List<String> out = new ArrayList<>();
        config.log.clearListeners();
        config.log.addListener(new Log.IListener() {
            @Override public void logOut(String msg) {}
            @Override public void logOutNoln(String msg) {}
            @Override public void logOut(IResponse result) {}
            @Override public void logError(String msg) { out.add(msg); }
            @Override public void logError(IResponse.IError r) { out.add(r.errorMsg() + " @" + r.pos().charStart()); }
            @Override public void logDiag(String msg) {}
            @Override public void indent(String chars) {}
        });
        Parser p = new Parser(config, config.smtFactory.createSource(text, null));
        java.io.StringWriter reprint = new java.io.StringWriter();
        SourcePrinter printer = new SourcePrinter(config, reprint, true);
        while (true) {
            ICommand c = p.parseCommand();
            ErrorCommand e = p.errorCommand();
            if (e != null) {
                out.add("error: " + SourcePrinter.write(config, e).trim());
                printer.print(e);
            }
            if (c != null) {
                out.add(SourcePrinter.write(config, c).trim());
                printer.print(c);
            }
            if (c == null && e == null && p.isEOD()) break;
        }
        reprint.append(p.peekToken().leadingTrivia());
        Assert.assertEquals("the input reprints exactly", text, reprint.toString());
        return out;
    }

    @Test
    public void unclosedCommandEndsAtTheNextCommand() throws Exception {
        Assert.assertEquals(List.of("(set-logic ALL)", NOT_CLOSED + " @16", "error: (assert (= 1 (", "(check-sat)"),
                parse("(set-logic ALL)\n(assert (= 1 (\n(check-sat)\n", true));
    }

    @Test
    public void withoutTheOptionTheNextCommandIsPartOfTheUnclosedOne() throws Exception {
        List<String> out = parse("(set-logic ALL)\n(assert (= 1 (\n(check-sat)\n", false);
        Assert.assertEquals(3, out.size());
        Assert.assertEquals("error: (assert (= 1 (\n(check-sat)", out.get(2));
    }

    @Test
    public void indentedCommandAndCommentsBetween() throws Exception {
        Assert.assertEquals(List.of(NOT_CLOSED + " @0", "error: (assert (=", "(check-sat)"),
                parse("(assert (=\n; a comment\n   (check-sat)\n", true));
    }

    @Test
    public void eachUnclosedCommandIsReportedOnce() throws Exception {
        Assert.assertEquals(List.of(NOT_CLOSED + " @0", "error: (declare-fun h (Int", NOT_CLOSED + " @20",
                "error: (assert (h", "(check-sat)"),
                parse("(declare-fun h (Int\n(assert (h\n(check-sat)", true));
    }

    @Test
    public void commandMissingOnlyItsLastParenthesis() throws Exception {
        Assert.assertEquals(List.of(NOT_CLOSED + " @0", "error: (push 1", "(pop 1)"),
                parse("(push 1\n(pop 1)\n", true));
    }

    /** However the command is cut off, the one error reported is that it is not closed */
    @Test
    public void unclosedCommandsOfEachShape() throws Exception {
        for (String c : List.of("(assert (= (h 1) (", "(assert (= (h 1)", "(declare-fun h (Int",
                "(define-fun f ((x Int)) Int (+ x", "(push", "(set-option :print-success", "(assert (! true :named",
                "(assert (let ((x", "(declare-datatypes ((L 0)) (((nil) (cons (hd Int)", "(assert (_ bv",
                "(define-sort S (X) (Array X", "(get-value (x", "(check-sat-assuming (p", "(set-info :source |a|",
                "(assert (forall ((x Int)) (match x ((")) {
            Assert.assertEquals(List.of(NOT_CLOSED + " @0", "error: " + c, "(check-sat)"),
                    parse(c + "\n(check-sat)\n", true));
        }
    }

    /** A solver's response is not a command: a get-model response's lines begin with (define-fun */
    @Test
    public void aResponseIsNotACommand() throws Exception {
        SMT.Configuration config = new SMT().smtConfig;
        config.recoverAtCommandStart = true;
        String model = "(\n(define-fun y () Int\n  2)\n(define-fun x () Int\n  1)\n)";
        Parser p = new Parser(config, config.smtFactory.createSource(model, null));
        IResponse r = p.parseResponse(model);
        Assert.assertFalse(config.defaultPrinter.toString(r), r.isError());
        Assert.assertEquals("((define-fun y () Int 2) (define-fun x () Int 1))", config.defaultPrinter.toString(r));
    }

    @Test
    public void aLineStartingWithATermIsNotACommand() throws Exception {
        Assert.assertEquals(List.of("(assert (and\n(f x)\n  (g y)))"), parse("(assert (and\n(f x)\n  (g y)))\n", true));
    }

    @Test
    public void aCommandNameMidLineIsNotACommand() throws Exception {
        List<String> out = parse("(assert (= 1 (check-sat)\n", true);
        Assert.assertFalse(out.toString(), out.contains(NOT_CLOSED + " @0"));
    }

    @Test
    public void aStringOrQuotedSymbolMayHoldACommandLine() throws Exception {
        Assert.assertEquals(List.of("(set-info :source |a\n(check-sat)|)", "(echo \"b\n(check-sat)\")"),
                parse("(set-info :source |a\n(check-sat)|)\n(echo \"b\n(check-sat)\")\n", true));
    }
}
