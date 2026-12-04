package org.smtlib.logic;

import org.smtlib.SMT;

import java.util.Collection;

import org.smtlib.IExpr;
import org.smtlib.IVisitor;
import org.smtlib.IExpr.IAttribute;
import org.smtlib.IExpr.ISymbol;

/** The logic QF_LRA: quantifier-free linear real arithmetic. */
public class QF_LRA extends LRA {

    /** Creates the logic with the given name and the attributes of its definition. */
    public QF_LRA(SMT.Configuration smtConfig, ISymbol name, Collection<IAttribute<?>> attributes) {
        super(smtConfig,name,attributes);
    }

    public void validExpression(IExpr expression) throws IVisitor.VisitorException {
        noQuantifiers(expression);
        super.validExpression(expression);
    }

}
