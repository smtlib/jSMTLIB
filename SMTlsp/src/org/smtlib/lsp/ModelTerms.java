package org.smtlib.lsp;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;

import org.eclipse.lsp4j.Position;
import org.smtlib.Utils;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IPos;
import org.smtlib.IVisitor;

/** Which terms of a document have a value in the model of its session: closed terms whose names are in scope
 *  at the end of the text that was run (the session's state, which is the last check-sat's while its answer
 *  applies) */
final class ModelTerms {
    private final ParsedDocument doc;
    /** The commands run whose declarations are still in scope: not undone by a pop or reset */
    private final List<ICommand> live = new ArrayList<>();

    /** The scope at the end of the first runEnd characters of the document */
    ModelTerms(ParsedDocument doc, int runEnd) {
        this.doc = doc;
        Deque<Integer> marks = new ArrayDeque<>();
        for (ICommand c : doc.commands()) {
            if (!PositionUtils.positioned(c)) continue;
            if (c.pos().charEnd() > runEnd) break;
            if (c instanceof ICommand.Ipush p) {
                for (int k = 0; k < p.number().intValue(); k++) marks.push(live.size());
            } else if (c instanceof ICommand.Ipop p) {
                for (int k = 0; k < p.number().intValue() && !marks.isEmpty(); k++) {
                    int m = marks.pop();
                    live.subList(m, live.size()).clear();
                }
            } else if (c instanceof ICommand.Ireset || c instanceof ICommand.Ireset_assertions) {
                live.clear();
                marks.clear();
            } else {
                live.add(c);
            }
        }
    }

    /** Whether a declaration of the document is in scope */
    boolean visible(IExpr.IIdentifier declaration) {
        IPos d = declaration.pos();
        if (d == null) return false;
        for (ICommand c : live) {
            if (c.pos().charStart() <= d.charStart() && d.charEnd() <= c.pos().charEnd()) return true;
        }
        return false;
    }

    /** The term at the position whose value hover shows, or null: a constant there (at a use or its
     *  declaration), or else the innermost term there (from anywhere in it but an argument identifier),
     *  if it is not a literal, has no free bound names, and its names are in scope */
    IExpr termAt(Position pos) {
        SymbolIndex index = doc.index();
        SymbolIndex.Occurrence o = index.at(pos);
        if (o != null && o.declaration() != null && index.kind(o.declaration()) == SymbolIndex.Kind.CONSTANT) {
            return visible(o.declaration()) ? o.node() : null;
        }
        SymbolIndex.Term t = index.termAt(pos);
        if (t == null || t.expr() instanceof IExpr.ILiteral) return null;
        // on an identifier, only the head of an application stands for the application
        if (o != null && !(t.expr() instanceof IExpr.IFcnExpr f && f.head().pos() != null
                && contains(f.head().pos(), o.node().pos()))) {
            return null;
        }
        return closedInScope(t.expr()) ? t.expr() : null;
    }

    /** Whether every name in the term is bound within it, a theory's, or declared in scope */
    private boolean closedInScope(IExpr term) {
        SymbolIndex index = doc.index();
        boolean[] ok = { true };
        try {
            term.accept(new IVisitor.TreeVisitor<Void>() {
                @Override
                public Void visit(IExpr.ISymbol s) {
                    IExpr.IIdentifier d = index.declarationOf(s);
                    if (d == null || d == s || !index.inDocument(d) || contains(term.pos(), d.pos())) return null;
                    if (index.kind(d) == SymbolIndex.Kind.VARIABLE || !visible(d)) ok[0] = false;
                    return null;
                }
            });
        } catch (IVisitor.VisitorException e) {
            Utils.jacocoNeverExecuted();   // the visitor throws nothing
            return false;
        }
        return ok[0];
    }

    private static boolean contains(IPos outer, IPos inner) {
        return outer != null && inner != null && outer.charStart() <= inner.charStart()
                && inner.charEnd() <= outer.charEnd();
    }
}
