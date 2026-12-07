package org.smtlib.lsp;

import org.eclipse.lsp4j.Position;

/** Positions in a document's text: LSP positions (lines and UTF-16 columns) and the symbol at one */
final class TextPositions {

    private TextPositions() {}

    /** The character offset of the position in the text (line ends: LF, CRLF or CR), or -1 if outside it */
    static int offset(String text, Position p) {
        int line = 0;
        int i = 0;
        while (line < p.getLine()) {
            if (i >= text.length()) return -1;
            char c = text.charAt(i++);
            if (c == '\n' || (c == '\r' && (i >= text.length() || text.charAt(i) != '\n'))) line++;
        }
        int off = i + p.getCharacter();
        return off <= text.length() ? off : -1;
    }

    private static boolean symbolChar(char c) {
        return Character.isLetterOrDigit(c) && c < 128 || "~!@$%^&*_-+=<>.?/".indexOf(c) >= 0;
    }

    /**
     * The symbol at (or just before) the offset as written: a simple symbol, or a |quoted| symbol with
     * its bars; null if there is none
     */
    static String symbolAt(String text, int offset) {
        if (offset < 0 || offset > text.length()) return null;
        // inside a quoted symbol: an odd number of bars on the line before the offset
        int lineStart = Math.max(text.lastIndexOf('\n', offset - 1), text.lastIndexOf('\r', offset - 1)) + 1;
        int bars = 0;
        int lastBar = -1;
        for (int i = lineStart; i < offset; i++) {
            if (text.charAt(i) == '|') {
                bars++;
                lastBar = i;
            }
        }
        if (bars % 2 == 1) {
            int close = text.indexOf('|', offset);
            return close < 0 ? null : text.substring(lastBar, close + 1);
        }
        if (offset < text.length() && text.charAt(offset) == '|') {
            int close = text.indexOf('|', offset + 1);
            return close < 0 ? null : text.substring(offset, close + 1);
        }
        int s = offset;
        while (s > 0 && symbolChar(text.charAt(s - 1))) s--;
        int e = offset;
        while (e < text.length() && symbolChar(text.charAt(e))) e++;
        if (s == e || Character.isDigit(text.charAt(s))) return null;
        return text.substring(s, e);
    }
}
