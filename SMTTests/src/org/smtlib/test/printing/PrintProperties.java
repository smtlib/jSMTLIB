package org.smtlib.test.printing;

import java.util.ArrayList;
import java.util.List;

import org.junit.Assert;
import org.smtlib.SMT;
import org.smtlib.sexpr.ILexToken;
import org.smtlib.sexpr.Lexer;
import org.smtlib.sexpr.SourcePrinter;

/**
 * The properties every script must have (#222, #92): its tokens and their trivia cover the text; trivia holds only
 * whitespace and comments; and, for a script without lexical errors, SourcePrinter's layout (COMMENTS, NOTRIVIA)
 * keeps the tokens (re-read from its output), is idempotent, and keeps every comment in order (or, without
 * comments, prints none). A script with a lexical error is laid out unchanged.
 */
final class PrintProperties {

    static final int[] WIDTHS = { 80, 20 };

    private static final SourcePrinter.Trivia[] LAYOUTS = { SourcePrinter.Trivia.COMMENTS, SourcePrinter.Trivia.NOTRIVIA };

    private PrintProperties() {}

    static void check(String text, String label) {
        SMT.Configuration config = new SMT().smtConfig;
        List<ILexToken> st = Lexer.tokens(config, text);
        Assert.assertTrue(label + ": tokens cover the text", covers(st, text));
        if (hasLexicalError(st, text)) {
            for (SourcePrinter.Trivia trivia : LAYOUTS) {
                Assert.assertEquals(label + ": a script with a lexical error is laid out unchanged (" + trivia + ")",
                        text, SourcePrinter.format(config, text, trivia, 80, 2));
            }
            return;
        }
        for (int width : WIDTHS) {
            for (SourcePrinter.Trivia trivia : LAYOUTS) {
                boolean comments = trivia == SourcePrinter.Trivia.COMMENTS;
                String what = label + " (" + trivia + ", width " + width + ")";
                String out = SourcePrinter.format(config, text, trivia, width, 2);
                List<ILexToken> again = Lexer.tokens(config, out);
                Assert.assertEquals(what + ": tokens\n" + out, tokens(st), tokens(again));
                Assert.assertEquals(what + ": idempotent", out, SourcePrinter.format(config, out, trivia, width, 2));
                Assert.assertEquals(what + ": comments\n" + out, comments ? comments(st) : List.of(), comments(again));
                Assert.assertFalse(what + ": starts with a line break\n" + out, out.startsWith("\n"));
                Assert.assertTrue(what + ": trailing white space between tokens\n" + out, noTrailingSpace(again));
            }
        }
    }

    /** Whether each token's trivia begins where the previous token ends, from the start of the text */
    static boolean covers(List<ILexToken> st, String text) {
        int end = 0;
        for (ILexToken t : st) {
            if (t.triviaStart() != end) return false;
            if (!text.substring(end, t.pos().charStart()).equals(t.leadingTrivia())) return false;
            end = t.triviaStart() + t.leadingTrivia().length() + t.sourceText().length();
        }
        return true;
    }

    /** Whether the script has a lexical error: an error token, something other than whitespace and comments
     *  between tokens, or text after an end-of-input character */
    static boolean hasLexicalError(List<ILexToken> st, String text) {
        for (ILexToken t : st) {
            if (t.isError() || !isTrivia(t.leadingTrivia())) return true;
        }
        ILexToken eod = st.get(st.size() - 1);
        return eod.pos().charStart() + eod.sourceText().length() < text.length();
    }

    /** Whether the text is SMT-LIB whitespace (space, tab, CR, LF) and comments only */
    static boolean isTrivia(String s) {
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c == ';') {
                while (i + 1 < s.length() && s.charAt(i + 1) != '\n' && s.charAt(i + 1) != '\r') i++;
            } else if (c != ' ' && c != '\t' && c != '\r' && c != '\n') {
                return false;
            }
        }
        return true;
    }

    /** Whether no line of the trivia between tokens ends with spaces or tabs (comments may) */
    static boolean noTrailingSpace(List<ILexToken> st) {
        for (ILexToken t : st) {
            String[] lines = t.leadingTrivia().split("\\r\\n|\\r|\\n", -1);
            for (int i = 0; i < lines.length - 1; i++) {
                if (!lines[i].contains(";") && !lines[i].isEmpty()) return false;
            }
        }
        return true;
    }

    /** The comments of the script, each without its line terminator, in order */
    static List<String> comments(List<ILexToken> st) {
        List<String> list = new ArrayList<>();
        for (ILexToken t : st) {
            String trivia = t.leadingTrivia();
            for (int i = trivia.indexOf(';'); i >= 0; i = trivia.indexOf(';', i)) {
                int e = i;
                while (e < trivia.length() && trivia.charAt(e) != '\n' && trivia.charAt(e) != '\r') e++;
                list.add(trivia.substring(i, e));
                i = e;
            }
        }
        return list;
    }

    static List<String> tokens(List<ILexToken> st) {
        List<String> list = new ArrayList<>();
        for (ILexToken t : st) list.add(t.kind() + " " + t.sourceText());
        return list;
    }
}
