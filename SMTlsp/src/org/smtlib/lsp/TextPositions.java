package org.smtlib.lsp;

import org.eclipse.lsp4j.Position;

/** Positions in a document's text: LSP positions (lines and UTF-16 columns) as offsets */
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
}
