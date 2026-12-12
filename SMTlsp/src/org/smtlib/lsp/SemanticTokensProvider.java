package org.smtlib.lsp;

import org.eclipse.lsp4j.SemanticTokens;
import org.eclipse.lsp4j.SemanticTokensLegend;
import org.smtlib.SMT;
import org.smtlib.sexpr.ILexToken;
import org.smtlib.sexpr.Lexer;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * Semantic tokens: literals, keywords (reserved words), attribute and option keywords, comments, and for
 * a symbol type checking linked, its role: a sort, a function or constant declared in the document, a
 * bound variable or parameter, or a theory's sort or symbol (defaultLibrary). Symbols not linked (logic
 * names, symbols of commands that failed to check) are left to the client's grammar, as are tokens
 * spanning lines.
 */
final class SemanticTokensProvider {

    private SemanticTokensProvider() {}

    static final List<String> TYPES = List.of("keyword", "function", "variable", "parameter", "number", "string",
            "comment", "property", "type");
    static final List<String> MODIFIERS = List.of("declaration", "readonly", "defaultLibrary");

    static SemanticTokensLegend legend() {
        return new SemanticTokensLegend(TYPES, MODIFIERS);
    }

    private record Tok(int line, int character, int length, int type, int modifiers) {}

    static SemanticTokens of(SMT.Configuration config, String text, ParsedDocument doc) {
        int[] lineStarts = lineStarts(text);
        Map<Long, SymbolIndex.Occurrence> byStart = new HashMap<>();
        if (doc != null && doc.text().equals(text)) {
            for (SymbolIndex.Occurrence o : doc.index().occurrences()) {
                byStart.put(key(o.range().getStart().getLine(), o.range().getStart().getCharacter()), o);
            }
        }
        List<Tok> toks = new ArrayList<>();
        for (ILexToken t : Lexer.tokens(config, text)) {
            String lead = t.leadingTrivia();
            int leadStart = t.triviaStart();
            for (int i = lead.indexOf(';'); i >= 0; i = lead.indexOf(';', i + 1)) {
                int e = i;
                while (e < lead.length() && lead.charAt(e) != '\n' && lead.charAt(e) != '\r') e++;
                add(toks, lineStarts, leadStart + i, e - i, TYPES.indexOf("comment"), 0);
                i = e;
            }
            String s = t.sourceText();
            if (t.isLP() || t.isRP() || t.isEOD() || t.isError() || s.indexOf('\n') >= 0 || s.indexOf('\r') >= 0) continue;
            char c = s.charAt(0);
            int type = -1;
            int mods = 0;
            if (c == ':') type = TYPES.indexOf("property");
            else if (c == '"') type = TYPES.indexOf("string");
            else if (Character.isDigit(c) || c == '#') type = TYPES.indexOf("number");
            else if (config.reservedWords.contains(s)) type = TYPES.indexOf("keyword");
            else {
                int line = lineOf(lineStarts, t.pos().charStart());
                SymbolIndex.Occurrence o = byStart.get(key(line, t.pos().charStart() - lineStarts[line]));
                if (o != null && o.declaration() != null) {
                    SymbolIndex.Kind kind = doc.index().kind(o.declaration());
                    if (o.sortName() || kind == SymbolIndex.Kind.TYPE) {
                        type = TYPES.indexOf("type");
                        if (!doc.index().inDocument(o.declaration())) mods = bit("defaultLibrary");
                    } else if (!doc.index().inDocument(o.declaration())) {
                        type = TYPES.indexOf("function");
                        mods = bit("defaultLibrary");
                    } else if (kind == SymbolIndex.Kind.FUNCTION) {
                        type = TYPES.indexOf("function");
                    } else if (kind == SymbolIndex.Kind.CONSTANT) {
                        type = TYPES.indexOf("variable");
                        mods = bit("readonly");
                    } else if (kind == SymbolIndex.Kind.VARIABLE) {
                        type = TYPES.indexOf("parameter");
                    }
                    if (type >= 0 && o.node() == o.declaration()) mods |= bit("declaration");
                }
            }
            if (type >= 0) add(toks, lineStarts, t.pos().charStart(), s.length(), type, mods);
        }
        toks.sort((a, b) -> a.line() != b.line() ? Integer.compare(a.line(), b.line())
                : Integer.compare(a.character(), b.character()));
        List<Integer> data = new ArrayList<>();
        int prevLine = 0;
        int prevChar = 0;
        for (Tok k : toks) {
            data.add(k.line() - prevLine);
            data.add(k.line() == prevLine ? k.character() - prevChar : k.character());
            data.add(k.length());
            data.add(k.type());
            data.add(k.modifiers());
            prevLine = k.line();
            prevChar = k.character();
        }
        return new SemanticTokens(data);
    }

    private static int bit(String modifier) {
        return 1 << MODIFIERS.indexOf(modifier);
    }

    private static long key(int line, int character) {
        return ((long) line << 32) | character;
    }

    private static void add(List<Tok> toks, int[] lineStarts, int offset, int length, int type, int mods) {
        int line = lineOf(lineStarts, offset);
        toks.add(new Tok(line, offset - lineStarts[line], length, type, mods));
    }

    /** The offset at which each line starts (line ends: LF, CRLF or CR) */
    private static int[] lineStarts(String text) {
        List<Integer> starts = new ArrayList<>(List.of(0));
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (c == '\n' || (c == '\r' && (i + 1 >= text.length() || text.charAt(i + 1) != '\n'))) starts.add(i + 1);
        }
        return starts.stream().mapToInt(Integer::intValue).toArray();
    }

    private static int lineOf(int[] lineStarts, int offset) {
        int i = java.util.Arrays.binarySearch(lineStarts, offset);
        return i >= 0 ? i : -i - 2;
    }
}
