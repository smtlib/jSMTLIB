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

/** The logic AUFNIRA: quantified formulas over arrays, uninterpreted functions and nonlinear mixed integer
 *  and real arithmetic. */
public class AUFNIRA extends Logic {

    /** Creates the logic with the given name and the attributes of its definition. */
    public AUFNIRA(SMT.Configuration smtConfig, ISymbol name, Collection<IAttribute<?>> attributes) {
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

    // The Int-to-Real reading in its :extensions is TypeChecker.widensToReal
}
