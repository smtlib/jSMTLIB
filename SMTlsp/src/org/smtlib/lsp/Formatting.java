package org.smtlib.lsp;

import java.util.List;

import org.eclipse.lsp4j.Position;
import org.eclipse.lsp4j.Range;
import org.eclipse.lsp4j.TextEdit;
import org.smtlib.SMT;
import org.smtlib.sexpr.PrettyPrinter;
import org.smtlib.sexpr.ScriptText;
import org.smtlib.sexpr.ScriptText.Kind;
import org.smtlib.sexpr.ScriptText.Token;

/**
 * Document and range formatting: the pretty printer of #222, keeping comments. A range is widened to the
 * top-level forms it touches, which are re-printed from the first one's first token to the last one's last
 * token; text outside them, including comments before or after them, is unchanged.
 */
final class Formatting {

    /** The width the formatted text should fit in */
    static final int WIDTH = 80;

    private Formatting() {}

    /** The edits formatting the whole text: none if it is unchanged or has a lexical error */
    static List<TextEdit> document(SMT.Configuration config, String text) {
        String pretty = PrettyPrinter.print(ScriptText.of(config, text), true, WIDTH);
        if (pretty.equals(text)) return List.of();
        return List.of(new TextEdit(new Range(new Position(0, 0), Selections.position(text, text.length())), pretty));
    }

    /** The edits formatting the top-level forms the range touches */
    static List<TextEdit> range(SMT.Configuration config, String text, Range range) {
        int from = offset(text, range.getStart());
        int to = offset(text, range.getEnd());
        List<Token> tokens = ScriptText.of(config, text).tokens();
        int first = -1;
        int last = -1;
        int i = 0;
        while (tokens.get(i).kind() != Kind.EOD) {
            int end = formEnd(tokens, i);
            Token close = tokens.get(end);
            if (tokens.get(i).start() <= to && close.start() + close.text().length() >= from) {
                if (first < 0) first = i;
                last = end;
            }
            i = end + 1;
        }
        if (first < 0) return List.of();
        int start = tokens.get(first).start();
        int stop = tokens.get(last).start() + tokens.get(last).text().length();
        String pretty = PrettyPrinter.print(ScriptText.of(config, text.substring(start, stop)), true, WIDTH);
        pretty = pretty.stripTrailing();
        // a form sharing a line with the one before or after it goes onto a line of its own
        String before = tokens.get(first).leading();
        if (first > 0 && before.indexOf('\n') < 0 && before.indexOf('\r') < 0) {
            start -= before.length();
            pretty = "\n" + pretty;
        }
        Token next = tokens.get(last + 1);
        if (next.kind() != Kind.EOD && next.leading().indexOf('\n') < 0 && next.leading().indexOf('\r') < 0) {
            stop += next.leading().length();
            pretty = pretty + "\n";
        }
        if (pretty.equals(text.substring(start, stop))) return List.of();
        return List.of(new TextEdit(
                new Range(Selections.position(text, start), Selections.position(text, stop)), pretty));
    }

    /** The index of the last token of the top-level form starting at token i: its ')', or the last token
     *  before the end of input if it is not closed */
    private static int formEnd(List<Token> tokens, int i) {
        if (tokens.get(i).kind() != Kind.LP) return i;
        int depth = 0;
        for (int j = i; tokens.get(j).kind() != Kind.EOD; j++) {
            Kind k = tokens.get(j).kind();
            if (k == Kind.LP) depth++;
            else if (k == Kind.RP && --depth == 0) return j;
        }
        return tokens.size() - 2;
    }

    /** The offset of the position, clamped to the text */
    private static int offset(String text, Position p) {
        int off = TextPositions.offset(text, p);
        return off < 0 ? text.length() : off;
    }
}
