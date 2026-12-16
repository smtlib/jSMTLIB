package org.smtlib.lsp;

import org.eclipse.lsp4j.Position;
import org.eclipse.lsp4j.Range;
import org.eclipse.lsp4j.SelectionRange;
import org.smtlib.sexpr.ILexToken;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;

/** Selection ranges from a script's tokens: the token at a position, then each enclosing list */
final class Selections {

    private Selections() {}

    /** The selection range at the position: the token there (if any), then the enclosing lists; for a
     *  position outside the text, the empty range at it */
    static SelectionRange at(List<ILexToken> tokens, String text, Position p) {
        int offset = TextPositions.offset(text, p);
        // a position outside the text: just the position itself
        if (offset < 0) return new SelectionRange(new Range(p, p), null);
        // spans [start, end) of the token at the offset and of every list containing it
        List<int[]> spans = new ArrayList<>();
        Deque<Integer> open = new ArrayDeque<>();
        List<int[]> lists = new ArrayList<>();
        for (ILexToken t : tokens) {
            int s = t.pos().charStart();
            int e = t.pos().charEnd();
            if (t.isLP()) open.push(s);
            else if (t.isRP()) { if (!open.isEmpty()) lists.add(new int[] { open.pop(), e }); }
            else if (t.isEOD()) { while (!open.isEmpty()) lists.add(new int[] { open.pop(), text.length() }); }
            else if (offset >= s && offset <= e && spans.isEmpty()) spans.add(new int[] { s, e });
        }
        lists.removeIf(l -> offset < l[0] || offset > l[1]);
        lists.sort((a, b) -> Integer.compare(a[1] - a[0], b[1] - b[0]));
        spans.addAll(lists);
        if (spans.isEmpty()) spans.add(new int[] { offset, offset });
        SelectionRange outer = null;
        for (int i = spans.size() - 1; i >= 0; i--) {
            int[] sp = spans.get(i);
            outer = new SelectionRange(new Range(position(text, sp[0]), position(text, sp[1])), outer);
        }
        return outer;
    }

    /** The LSP position of the offset (line ends: LF, CRLF or CR) */
    static Position position(String text, int offset) {
        int line = 0;
        int lineStart = 0;
        for (int i = 0; i < offset && i < text.length(); i++) {
            char c = text.charAt(i);
            if (c == '\n' || (c == '\r' && (i + 1 >= text.length() || text.charAt(i + 1) != '\n'))) {
                line++;
                lineStart = i + 1;
            }
        }
        return new Position(line, offset - lineStart);
    }
}
