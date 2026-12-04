package org.smtlib.logic;

import org.smtlib.SMT;

import java.util.Collection;

import org.smtlib.IExpr.IAttribute;
import org.smtlib.IExpr.ISymbol;

/** Quantifier-free, with uninterpreted functions and sorts permitted -- identical
 *  restrictions to QF_UF, all inherited from it (the bit-vector vs. plain-UF distinction is
 *  carried entirely by the bundled theory signature, not by any extra syntactic restriction
 *  here). */
public class QF_UFBV extends QF_UF {

    /** Creates the logic with the given name and the attributes of its definition. */
    public QF_UFBV(SMT.Configuration smtConfig, ISymbol name, Collection<IAttribute<?>> attributes) {
        super(smtConfig,name,attributes);
    }

}
