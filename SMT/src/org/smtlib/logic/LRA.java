package org.smtlib.logic;

import org.smtlib.Content;

import org.smtlib.SMT;

import java.util.Collection;
import java.util.List;

import org.smtlib.IExpr;
import org.smtlib.ISort;
import org.smtlib.IVisitor;
import org.smtlib.Utils;
import org.smtlib.IExpr.*;

/** This logic does not allow uninterpreted functions or nonlinear arithmetic terms */
public class LRA extends Logic {

    /** Creates the logic with the given name and the attributes of its definition. */
    public LRA(SMT.Configuration smtConfig, ISymbol name, Collection<IAttribute<?>> attributes) {
        super(smtConfig,name,attributes);
    }

    @Override
    public void validExpression(IExpr expression) throws IVisitor.VisitorException {
        IVisitor<Void> visitor = new IVisitor.TreeVisitor<Void>() {
            @Override
            public Void visit(IExpr.IFcnExpr e) throws IVisitor.VisitorException {
                IQualifiedIdentifier fcn = e.head();
                if (Content.is(fcn, Utils.MULT)) {
                    List<IExpr> factors = nonCoefficients(e, LRA.this::isRealConst);
                    if (factors.size() > 1) throw restrictionError(e, "The expression must be linear");
                    for (IExpr f : factors) f.accept(this);
                } else if (Content.is(fcn, Utils.SLASH)) {
                    if (!nonCoefficients(e, LRA.this::isRealConst).isEmpty()) {
                        throw restrictionError(e, "The expression must be linear");
                    }
                } else {
                    super.visit(e); // checks all the arguments
                }
                return (Void)null;
            }
        };
        expression.accept(visitor);
    }

    @Override
    public void checkFcnDeclaration(IExpr.IIdentifier id, List<ISort> argSorts, ISort resultSort, /*@Nullable*/IExpr definition) throws IVisitor.VisitorException {
        // May declare constants, but not functions without definitions
        noFunctions(id,argSorts,resultSort,definition);
    }

    @Override
    public void checkSortDeclaration(IIdentifier id, List<ISort.IParameter> params, ISort expr) throws IVisitor.VisitorException {
        noSorts(id,params,expr);
    }
}
