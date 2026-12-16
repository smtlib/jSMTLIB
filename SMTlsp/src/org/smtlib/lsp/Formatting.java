package org.smtlib.lsp;

import java.util.List;

import org.eclipse.lsp4j.Position;
import org.eclipse.lsp4j.Range;
import org.eclipse.lsp4j.TextEdit;
import org.smtlib.SMT;
import org.smtlib.sexpr.ILexToken;
import org.smtlib.sexpr.Lexer;
import org.smtlib.sexpr.SourcePrinter;

/**
 * Document and range formatting: SourcePrinter's layout, keeping comments. A range is widened to the
 * top-level forms it touches, which are re-printed from the first one's first token to the last one's last
 * token; text outside them, including comments before or after them, is unchanged.
 */
final class Formatting {

    /** The width the formatted text should fit in */
    static final int WIDTH = SourcePrinter.DEFAULT_WIDTH;

    private Formatting() {}

    /** The edits formatting the whole text: none if it is unchanged or has a lexical error */
    static List<TextEdit> document(SMT.Configuration config, String text) {
        String pretty = format(config, text);
        if (pretty.equals(text)) return List.of();
        return List.of(new TextEdit(new Range(new Position(0, 0), Selections.position(text, text.length())), pretty));
    }

    /** The edits formatting the top-level forms the range touches */
    static List<TextEdit> range(SMT.Configuration config, String text, Range range) {
        int from = offset(text, range.getStart());
        int to = offset(text, range.getEnd());
        List<ILexToken> tokens = Lexer.tokens(config, text);
        int first = -1;
        int last = -1;
        int i = 0;
        while (!tokens.get(i).isEOD()) {
            int end = formEnd(tokens, i);
            if (tokens.get(i).pos().charStart() <= to && tokens.get(end).pos().charEnd() >= from) {
                if (first < 0) first = i;
                last = end;
            }
            i = end + 1;
        }
        if (first < 0) return List.of();
        int start = tokens.get(first).pos().charStart();
        int stop = tokens.get(last).pos().charEnd();
        String pretty = format(config, text.substring(start, stop));
        pretty = pretty.stripTrailing();
        // a form sharing a line with the one before or after it goes onto a line of its own
        String before = tokens.get(first).leadingTrivia();
        if (first > 0 && before.indexOf('\n') < 0 && before.indexOf('\r') < 0) {
            start -= before.length();
            pretty = "\n" + pretty;
        }
        ILexToken next = tokens.get(last + 1);
        String after = next.leadingTrivia();
        if (!next.isEOD() && after.indexOf('\n') < 0 && after.indexOf('\r') < 0) {
            stop += after.length();
            pretty = pretty + "\n";
        }
        if (pretty.equals(text.substring(start, stop))) return List.of();
        return List.of(new TextEdit(
                new Range(Selections.position(text, start), Selections.position(text, stop)), pretty));
    }

    /** The text laid out, keeping comments; unchanged if it has a lexical error */
    private static String format(SMT.Configuration config, String text) {
        return SourcePrinter.format(config, text, SourcePrinter.Trivia.COMMENTS, WIDTH, SourcePrinter.DEFAULT_INDENT);
    }

    /** The index of the last token of the top-level form starting at token i: its ')', or the last token
     *  before the end of input if it is not closed */
    private static int formEnd(List<ILexToken> tokens, int i) {
        if (!tokens.get(i).isLP()) return i;
        int depth = 0;
        for (int j = i; !tokens.get(j).isEOD(); j++) {
            ILexToken t = tokens.get(j);
            if (t.isLP()) depth++;
            else if (t.isRP() && --depth == 0) return j;
        }
        return tokens.size() - 2;
    }

    /** The offset of the position, clamped to the text */
    private static int offset(String text, Position p) {
        int off = TextPositions.offset(text, p);
        return off < 0 ? text.length() : off;
    }
}
