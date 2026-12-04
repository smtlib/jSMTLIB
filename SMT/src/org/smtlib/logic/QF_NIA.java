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

/** The logic QF_NIA: quantifier-free nonlinear integer arithmetic. */
public class QF_NIA extends Logic {

    /** Creates the logic with the given name and the attributes of its definition. */
    public QF_NIA(SMT.Configuration smtConfig, ISymbol name, Collection<IAttribute<?>> attributes) {
        super(smtConfig,name,attributes);
    }

    public void checkFcnDeclaration(IExpr.IIdentifier id, List<ISort> argSorts, ISort resultSort, /*@Nullable*/IExpr definition) throws IVisitor.VisitorException {
        // May declare constants, but not functions without definitions
        noFunctions(id,argSorts,resultSort,definition);
    }

    public void validExpression(IExpr expression) throws IVisitor.VisitorException {
        noQuantifiers(expression);
        noExponentiation(expression);
    }

    public void checkSortDeclaration(IIdentifier id, List<ISort.IParameter> params, ISort expr) throws IVisitor.VisitorException {
        noSorts(id,params,expr);
    }


}
