package org.smtlib.test;

import java.util.List;

import org.junit.Assert;
import org.junit.Test;
import org.junit.function.ThrowingRunnable;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IExpr.IConstructor;
import org.smtlib.IExpr.IDeclaration;
import org.smtlib.ISort;
import org.smtlib.SMT;

/** A structure whose arguments alone show it is illegal -- a list the grammar requires to be
 *  non-empty is empty, or lists that must correspond differ in length or arity -- is not
 *  constructible: the constructor, and so the factory, throws IllegalArgumentException (#174).
 *  The parser reports the same cases as errors before constructing anything. */
public class StructureLegalityApiTests {

    final SMT.Configuration config = new SMT.Configuration();
    final IExpr.IFactory f = config.exprFactory;
    final ICommand.IFactory cf = config.commandFactory;
    final ISort.IFactory sf = config.sortFactory;

    final IExpr t = f.symbol("true");
    final IDeclaration x = f.declaration(f.symbol("x"), sf.Bool());
    final IConstructor nil = f.constructor(f.symbol("nil"), List.of());

    private static void rejects(String expectedMsg, ThrowingRunnable r) {
        IllegalArgumentException e = Assert.assertThrows(IllegalArgumentException.class, r);
        Assert.assertEquals(expectedMsg, e.getMessage());
    }

    @Test
    public void emptyTerms() {
        rejects("A function application must have at least one argument", () -> f.fcn(f.symbol("f"), List.of()));
        rejects("A function application must have at least one argument", () -> f.fcn(f.symbol("f")));
        rejects("At least one variable must be bound by forall", () -> f.forall(List.of(), t));
        rejects("At least one variable must be bound by forall", () -> f.forall(List.of(), t, List.of()));
        rejects("At least one variable must be bound by exists", () -> f.exists(List.of(), t));
        rejects("At least one variable must be bound by lambda", () -> f.lambda(List.of(), t));
        rejects("At least one variable must be bound by let", () -> f.let(List.of(), t));
        rejects("An annotated term must have at least one attribute", () -> f.attributedExpr(t, List.of()));
        rejects("An indexed identifier must have at least one index", () -> f.id(f.symbol("extract"), List.of()));
        rejects("A match expression must have at least one case", () -> f.match(t, List.of()));
    }

    @Test
    public void okTerms() {
        Assert.assertEquals("(f true)", config.defaultPrinter.toString(f.fcn(f.symbol("f"), t)));
        Assert.assertEquals("(forall ((x Bool)) x)", config.defaultPrinter.toString(f.forall(List.of(x), x.parameter())));
        // an empty pattern list means no annotation, not an annotation with no attributes
        Assert.assertEquals("(forall ((x Bool)) x)",
                config.defaultPrinter.toString(f.forall(List.of(x), x.parameter(), List.of())));
        Assert.assertEquals("(exists ((x Bool)) x)",
                config.defaultPrinter.toString(f.exists(List.of(x), x.parameter(), List.of())));
        Assert.assertEquals("(let ((y true)) y)",
                config.defaultPrinter.toString(f.let(List.of(f.binding(f.symbol("y"), t)), f.symbol("y"))));
    }

    @Test
    public void emptyDatatype() {
        rejects("A datatype must have at least one constructor", () -> f.datatype(List.of(), null));
        rejects("A par list must have at least one sort parameter", () -> f.datatype(List.of(nil), List.of()));
    }

    @Test
    public void defineFunsRec() {
        IExpr.IFunctionDeclaration g = f.functionDeclaration(f.symbol("g"), List.of(), sf.Bool());
        rejects("define-funs-rec must have at least one function declaration", () -> cf.define_funs_rec(List.of(), List.of()));
        rejects("The number of function declarations (1) must equal the number of bodies (2)",
                () -> cf.define_funs_rec(List.of(g), List.of(t, t)));
        rejects("The number of function declarations (1) must equal the number of bodies (0)",
                () -> cf.define_funs_rec(List.of(g), List.of()));
        Assert.assertEquals(1, cf.define_funs_rec(List.of(g), List.of(t)).bodies().size());
    }

    @Test
    public void declareDatatypes() {
        IExpr.ISortDeclaration a0 = f.sortDeclaration(f.symbol("A"), f.numeral(0));
        IExpr.ISortDeclaration b0 = f.sortDeclaration(f.symbol("B"), f.numeral(0));
        IExpr.ISortDeclaration c1 = f.sortDeclaration(f.symbol("C"), f.numeral(1));
        ISort.IDatatype plain = f.datatype(List.of(nil), null);
        ISort.IDatatype par1 = f.datatype(List.of(nil), List.of(f.symbol("X")));
        rejects("declare-datatypes must have at least one sort declaration", () -> cf.declare_datatypes(List.of(), List.of()));
        rejects("The number of sort declarations (2) must equal the number of datatype declarations (1)",
                () -> cf.declare_datatypes(List.of(a0, b0), List.of(plain)));
        rejects("Arity 1 of sort C does not match the number of sort parameters (0)",
                () -> cf.declare_datatypes(List.of(c1), List.of(plain)));
        rejects("Arity 0 of sort A does not match the number of sort parameters (1)",
                () -> cf.declare_datatype(a0, par1));
        Assert.assertEquals(1, cf.declare_datatypes(List.of(c1), List.of(par1)).datatypes().size());
        Assert.assertEquals(a0, cf.declare_datatype(a0, plain).sortDeclaration());
    }
}
