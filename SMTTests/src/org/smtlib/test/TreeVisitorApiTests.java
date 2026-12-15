/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.test;

import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.IExpr;
import org.smtlib.ILogic;
import org.smtlib.INode;
import org.smtlib.ITheory;
import org.smtlib.IParser;
import org.smtlib.IPos;
import org.smtlib.IResponse;
import org.smtlib.ISort;
import org.smtlib.IVisitor;
import org.smtlib.SMT;
import org.smtlib.impl.Pos;
import org.smtlib.impl.Response;

/** IVisitor.TreeVisitor, the visitor API code derives from to walk a tree (#177): its walks over sorts,
 *  logics, theories, responses and attribute lists, as a subclass sees them, and VisitorException's
 *  constructors. Each test records the leaves (symbols, keywords and literals) the walk reaches, in order. */
public class TreeVisitorApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private final SMT.Configuration config = new SMT.Configuration();
    private final IExpr.IFactory ef = config.exprFactory;
    private final ISort.IFactory sf = config.sortFactory;
    private final IResponse.IFactory rf = config.responseFactory;

    /** A tree visitor, as API code would write one, recording the leaves it reaches */
    static class Leaves extends IVisitor.TreeVisitor<Void> {
        final List<String> seen = new ArrayList<>();
        @Override public Void visit(IExpr.ISymbol e) { seen.add(e.value()); return null; }
        @Override public Void visit(IExpr.IKeyword e) { seen.add(e.value()); return null; }
        @Override public Void visit(IExpr.INumeral e) { seen.add(e.value().toString()); return null; }
        @Override public Void visit(IExpr.IDecimal e) { seen.add(e.value().toString()); return null; }
        @Override public Void visit(IExpr.IStringLiteral e) { seen.add("\"" + e.value() + "\""); return null; }
    }

    /** The leaves a tree visitor reaches from the node, separated by blanks */
    static String leaves(INode node) throws IVisitor.VisitorException {
        Leaves v = new Leaves();
        node.accept(v);
        return String.join(" ", v.seen);
    }

    private IParser parser(String text) {
        return config.smtFactory.createParser(config, config.smtFactory.createSource(text, null));
    }

    private IExpr expr(String text) throws Exception {
        IExpr e = parser(text).parseExpr();
        Assert.assertNotNull(text, e);
        return e;
    }

    private ISort sort(String text, List<ISort.IParameter> params) throws Exception {
        ISort s = parser(text).parseSort(params);
        Assert.assertNotNull(text, s);
        return s;
    }

    @Test
    public void sorts() throws Exception {
        Assert.assertEquals("Array Int Bool", leaves(sort("(Array Int Bool)", null)));
        ISort.IParameter x = sf.createSortParameter(ef.symbol("X"));
        Assert.assertEquals("X", leaves(x));
        Assert.assertEquals("Set X", leaves(sort("(Set X)", List.of(x))));
        ISort.IFcnSort f = sf.createFcnSort(new ISort[] { sort("Int", null), sort("Real", null) }, sort("Bool", null));
        Assert.assertEquals("Int Real Bool", leaves(f));
        Assert.assertEquals("Bool", leaves(sf.createFcnSort(new ISort[0], sort("Bool", null))));
        ISort.IAbbreviation ab = sf.createSortAbbreviation(ef.symbol("Pair"), List.of(x), sort("(P X X)", List.of(x)));
        Assert.assertEquals("Pair X P X X", leaves(ab));
        // A sort family (a declared sort symbol and its arity) is a leaf: the walk does not visit its parts
        ISort.IFamily fam = sf.createSortFamily(ef.symbol("U"), ef.numeral(1), null);
        Assert.assertEquals("", leaves(fam));
    }

    @Test
    public void logicsAndTheories() throws Exception {
        ILogic logic = parser("(logic QF_X :theories (Core Ints) :language \"text\" :extensions)").parseLogic();
        Assert.assertNotNull(logic);
        Assert.assertEquals("QF_X :theories Core Ints :language \"text\" :extensions", leaves(logic));
        ITheory theory = parser("(theory T :sorts ((S 0)) :funs ((f S S)) :definition \"d\")").parseTheory();
        Assert.assertNotNull(theory);
        Assert.assertEquals("T :sorts S 0 :funs f S S :definition \"d\"", leaves(theory));
        // built, not parsed, and with no attributes
        Assert.assertEquals("L", leaves(ef.logic(ef.symbol("L"), List.of())));
        Assert.assertEquals("T2", leaves(ef.theory(ef.symbol("T2"), List.of())));
    }

    @Test
    public void responses() throws Exception {
        // the success and check-sat responses are symbols
        Assert.assertEquals("success", leaves(rf.success()));
        Assert.assertEquals("unsat", leaves(rf.unsat()));
        Assert.assertEquals("", leaves(rf.error("no")));
        // a response of a kind API code defines, which dispatches to visit(IResponse)
        Assert.assertEquals("", leaves(new IResponse() {
            @Override public boolean isOK() { return true; }
            @Override public boolean isError() { return false; }
            @Override public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
        }));
        Assert.assertEquals("> f x 1 y",
                leaves(rf.get_assertions_response(List.of(expr("(> (f x) 1)"), expr("y")))));
        Assert.assertEquals("a b",
                leaves(rf.get_assignment_response(List.of(new Response.Pair<>(ef.symbol("a"), true),
                        new Response.Pair<>(ef.symbol("b"), false)))));
        Assert.assertEquals("x 1 y 2.5",
                leaves(rf.get_value_response(List.of(new Response.Pair<>(expr("x"), expr("1")),
                        new Response.Pair<>(expr("y"), expr("2.5"))))));
        Assert.assertEquals("a1 a2",
                leaves(rf.get_unsat_core_response(List.of(ef.symbol("a1"), ef.symbol("a2")))));
        Assert.assertEquals("p not q",
                leaves(rf.get_unsat_assumptions_response(List.of(expr("p"), expr("(not q)")))));
        Assert.assertEquals(":name \"z\" :version \"1\"",
                leaves(rf.get_info_response(List.of(ef.attribute(ef.keyword(":name"), ef.quotedString("\"z\"")),
                        ef.attribute(ef.keyword(":version"), ef.quotedString("\"1\""))))));
        Assert.assertEquals(":all-statistics", leaves(rf.get_info_response(ef.attribute(ef.keyword(":all-statistics")))));
        Assert.assertEquals("", leaves(rf.get_unsat_core_response(List.of())));
    }

    @Test
    public void visitorExceptionConstructors() {
        IPos pos = new Pos(1, 10, config.smtFactory.createSource("(check-sat)", null));
        RuntimeException cause = new RuntimeException("cause");
        IVisitor.VisitorException a = new IVisitor.VisitorException(cause);
        Assert.assertSame(cause, a.getCause());
        Assert.assertNull(a.pos());
        IVisitor.VisitorException b = new IVisitor.VisitorException(pos, cause);
        Assert.assertSame(cause, b.getCause());
        Assert.assertSame(pos, b.pos());
        IVisitor.VisitorException c = new IVisitor.VisitorException(pos, "msg");
        Assert.assertEquals("msg", c.getMessage());
        Assert.assertSame(pos, c.pos());
        c.setPos(null);
        Assert.assertNull(c.pos());
    }
}
