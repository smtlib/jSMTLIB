package org.smtlib.logic;

import org.smtlib.Content;

import java.util.Collection;
import java.util.List;

import org.smtlib.IExpr;
import org.smtlib.ISort;
import org.smtlib.IVisitor;
import org.smtlib.SMT;
import org.smtlib.Utils;
import org.smtlib.IExpr.IAttribute;
import org.smtlib.IExpr.IQualifiedIdentifier;
import org.smtlib.IExpr.ISymbol;

/** Common base for the difference logics QF_IDL and QF_RDL. Their :language allows closed
 *  quantifier-free formulas built with the Core connectives over Bool atoms and restricted
 *  arithmetic atoms (op a b), where op is &lt;, &lt;=, &gt;, &gt;=, = or distinct. A subclass checks
 *  the shape of each arithmetic atom. An n-ary distinct, which abbreviates its pairwise atoms, is allowed
 *  when every pair is an atom; the logics' text does not settle this (#270). */
public abstract class DifferenceLogic extends Logic {

    /** Creates the logic with the given name and the attributes of its definition. */
    public DifferenceLogic(SMT.Configuration smtConfig, ISymbol name, Collection<IAttribute<?>> attributes) {
        super(smtConfig,name,attributes);
    }

    /** "IDL" or "RDL", for error messages */
    protected abstract String kind();

    /** Checks the arguments of a binary arithmetic atom (op lhs rhs). */
    protected abstract void checkAtom(IExpr.IFcnExpr atom, IExpr lhs, IExpr rhs) throws IVisitor.VisitorException;

    @Override
    public void validExpression(IExpr expression) throws IVisitor.VisitorException {
        noQuantifiers(expression);
        IVisitor<Void> visitor = new IVisitor.TreeVisitor<Void>() {
            @Override
            public Void visit(IExpr.IFcnExpr e) throws IVisitor.VisitorException {
                IQualifiedIdentifier fcn = e.head();
                boolean eq = Content.is(fcn, Utils.EQ) || Content.is(fcn, Utils.DISTINCT);
                // Core connectives, including ite, = and distinct over Bool: check the operands
                if (Content.is(fcn, Utils.AND) || Content.is(fcn, Utils.OR) || Content.is(fcn, Utils.NOT)
                        || Content.is(fcn, Utils.IMPLIES) || Content.is(fcn, Utils.XOR)
                        || (Content.is(fcn, Utils.ITE) && isBool(e))
                        || (eq && isBool(e.args().get(0)))) {
                    return super.visit(e);
                }
                if (e.args().size() == 2 && (eq || Content.is(fcn, Utils.GE) || Content.is(fcn, Utils.GT)
                        || Content.is(fcn, Utils.LT) || Content.is(fcn, Utils.LE))) {
                    checkAtom(e, e.args().get(0), e.args().get(1));
                    return null;
                }
                if (e.args().size() > 2 && Content.is(fcn, Utils.DISTINCT)) {
                    List<IExpr> args = e.args();
                    for (int i = 0; i < args.size(); i++) {
                        for (int j = i + 1; j < args.size(); j++) checkAtom(e, args.get(i), args.get(j));
                    }
                    return null;
                }
                throw restrictionError(e, "Invalid operation in " + kind() + " logic");
            }
        };
        expression.accept(visitor);
    }

    private static boolean isBool(IExpr e) {
        ISort s = e.sort();
        return s != null && s.isBool();
    }

    /** True for (- x y) with x and y symbols */
    protected static boolean isDifferenceOfSymbols(IExpr e) {
        if (!(e instanceof IExpr.IFcnExpr)) return false;
        IExpr.IFcnExpr f = (IExpr.IFcnExpr) e;
        return Content.is(f.head(), Utils.MINUS) && f.args().size() == 2
                && f.args().get(0) instanceof ISymbol && f.args().get(1) instanceof ISymbol;
    }
}
