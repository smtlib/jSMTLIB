package org.smtlib.test;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.IExpr;
import org.smtlib.INode;
import org.smtlib.ISort;
import org.smtlib.IVisitor;
import org.smtlib.SMT;
import org.smtlib.SymbolTable;
import org.smtlib.TypeChecker;
import org.smtlib.solvers.Solver_simplify;

/** A visitor of expressions only (IVisitor.IExprVisitor) reports an internal error for anything else, rather
 *  than, as Simplify's Translator did, translating it as the text "null" (#258). */
public class ExprVisitorNonExpressionTest {

    private static void assertInternalError(INode node, IVisitor<?> visitor) {
        try {
            Object result = node.accept(visitor);
            Assert.fail("expected an internal error, got " + result);
        } catch (IVisitor.VisitorException e) {
            Assert.assertTrue(e.getMessage(), e.getMessage().startsWith("INTERNAL ERROR"));
        }
    }

    @Test
    public void simplifyTranslatorRejectsASort() {
        SMT.Configuration config = new SMT.Configuration();
        ISort bool = config.sortFactory.createSortExpression(config.exprFactory.symbol("Bool"));
        assertInternalError(bool, new Solver_simplify.Translator(config));
    }

    @Test
    public void typeCheckerRejectsAnAttribute() {
        SMT.Configuration config = new SMT.Configuration();
        IExpr.IAttribute<?> attr = config.exprFactory.attribute(config.exprFactory.keyword(":k"), config.exprFactory.numeral(1));
        assertInternalError(attr, new TypeChecker(new SymbolTable(config)));
    }

    /** A part of an expression (here a sorted-variable declaration) visited on its own is an internal error too */
    @Test
    public void typeCheckerRejectsADeclarationOnItsOwn() {
        SMT.Configuration config = new SMT.Configuration();
        ISort bool = config.sortFactory.createSortExpression(config.exprFactory.symbol("Bool"));
        IExpr.IDeclaration decl = config.exprFactory.declaration(config.exprFactory.symbol("x"), bool);
        assertInternalError(decl, new TypeChecker(new SymbolTable(config)));
    }
}
