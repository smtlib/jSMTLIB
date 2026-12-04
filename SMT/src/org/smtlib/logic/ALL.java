package org.smtlib.logic;

import org.smtlib.SMT;

import java.util.Collection;
import java.util.List;

import org.smtlib.IExpr;
import org.smtlib.ISort;
import org.smtlib.IVisitor;
import org.smtlib.IExpr.IAttribute;
import org.smtlib.IExpr.IIdentifier;
import org.smtlib.IExpr.ISymbol;

/** The logic ALL: every theory and feature the solver supports; jSMTLIB imposes no restrictions. */
public class ALL extends Logic {

    // ALL is the most general logic supported by a solver. Hence it is not well-defined and there are no build-in restrictions.
    // The effect of its use may vary from solver to solver; it may not even be supported by a given solver.

    /** Creates the logic with the given name and the attributes of its definition. */
    public ALL(SMT.Configuration smtConfig, ISymbol name, Collection<IAttribute<?>> attributes) {
        super(smtConfig,name,attributes);
    }

    @Override
    public void checkFcnDeclaration(IExpr.IIdentifier id, List<ISort> argSorts, ISort resultSort, /*@Nullable*/IExpr definition) throws IVisitor.VisitorException {
    }

    @Override
    public void validExpression(IExpr expression) throws IVisitor.VisitorException {
    }

    @Override
    public void checkSortDeclaration(IIdentifier id, List<ISort.IParameter> params, ISort expr) throws IVisitor.VisitorException {
    }

}
