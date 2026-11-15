package org.smtlib.lsp;

import org.eclipse.lsp4j.DocumentSymbol;
import org.eclipse.lsp4j.SymbolKind;
import org.smtlib.ICommand;
import org.smtlib.IPos;
import org.smtlib.ISource;

import java.util.ArrayList;
import java.util.List;

/**
 * Extracts LSP {@link DocumentSymbol} objects from a list of parsed SMT-LIB commands.
 *
 * Handles: declare-fun, declare-const, declare-sort, define-fun, define-sort,
 * define-fun-rec, set-logic, assert (unnamed).
 */
public class DocumentSymbolProvider {

    private DocumentSymbolProvider() {}

    /**
     * The symbols as a tree: each push level is a symbol ("push n") whose children are the declarations
     * made at that level, ending at the pop that removes it (or at the end of the document)
     */
    public static List<DocumentSymbol> extractTree(List<ICommand> commands, ISource source) {
        List<DocumentSymbol> top = new ArrayList<>();
        java.util.Deque<DocumentSymbol> levels = new java.util.ArrayDeque<>();
        DocumentSymbol last = null;
        for (ICommand cmd : commands) {
            IPos pos = posOf(cmd);
            if (cmd instanceof ICommand.Ipush p && pos != null) {
                for (int k = 0; k < p.number().intValue(); k++) {
                    DocumentSymbol level = symbol("push", SymbolKind.Namespace, pos, source);
                    level.setChildren(new ArrayList<>());
                    (levels.isEmpty() ? top : levels.peek().getChildren()).add(level);
                    levels.push(level);
                }
            } else if (cmd instanceof ICommand.Ipop p && pos != null) {
                for (int k = 0; k < p.number().intValue() && !levels.isEmpty(); k++) {
                    DocumentSymbol level = levels.pop();
                    level.getRange().setEnd(PositionUtils.toRange(pos).getEnd());
                }
            } else {
                DocumentSymbol sym = toSymbol(cmd, source);
                if (sym != null) (levels.isEmpty() ? top : levels.peek().getChildren()).add(sym);
            }
            if (pos != null) last = symbol("", SymbolKind.Null, pos, source);
        }
        // levels never popped end with the document's last command
        while (!levels.isEmpty() && last != null) levels.pop().getRange().setEnd(last.getRange().getEnd());
        return top;
    }

    /** The symbols as a flat list (for workspace symbols) */
    public static List<DocumentSymbol> extract(List<ICommand> commands, ISource source) {
        var result = new ArrayList<DocumentSymbol>();
        for (ICommand cmd : commands) {
            DocumentSymbol sym = toSymbol(cmd, source);
            if (sym != null) result.add(sym);
        }
        return result;
    }

    private static DocumentSymbol toSymbol(ICommand cmd, ISource source) {
        if (cmd instanceof ICommand.Ideclare_fun f) {
            return symbol(f.symbol().value(), SymbolKind.Function, posOf(cmd), source);
        }
        if (cmd instanceof ICommand.Ideclare_const c) {
            return symbol(c.symbol().value(), SymbolKind.Constant, posOf(cmd), source);
        }
        if (cmd instanceof ICommand.Ideclare_sort s) {
            return symbol(s.sortSymbol().value(), SymbolKind.Class, posOf(cmd), source);
        }
        if (cmd instanceof ICommand.Idefine_fun f) {
            return symbol(f.symbol().value(), SymbolKind.Function, posOf(cmd), source);
        }
        if (cmd instanceof ICommand.Idefine_sort s) {
            return symbol(s.sortSymbol().value(), SymbolKind.Class, posOf(cmd), source);
        }
        if (cmd instanceof ICommand.Iset_logic l) {
            return symbol("set-logic " + l.logic().value(), SymbolKind.Module, posOf(cmd), source);
        }
        return null;
    }

    private static IPos posOf(ICommand cmd) {
        if (cmd instanceof IPos.IPosable p) return p.pos();
        return null;
    }

    private static DocumentSymbol symbol(String name, SymbolKind kind, IPos pos, ISource source) {
        var range = (pos != null) ? PositionUtils.toRange(pos)
                : new org.eclipse.lsp4j.Range(
                        new org.eclipse.lsp4j.Position(0, 0),
                        new org.eclipse.lsp4j.Position(0, 0));
        var sym = new DocumentSymbol();
        sym.setName(name);
        sym.setKind(kind);
        sym.setRange(range);
        sym.setSelectionRange(range);
        return sym;
    }
}
