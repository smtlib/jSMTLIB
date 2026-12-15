/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.test;

import java.lang.reflect.InvocationHandler;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.Proxy;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IParser;
import org.smtlib.ISort;
import org.smtlib.IVisitor;
import org.smtlib.SMT;
import org.smtlib.SymbolTable;
import org.smtlib.TypeChecker;

/** Visitors given what they do not handle (#177): the default methods of IVisitor and IExprVisitor, and the
 *  TypeChecker's methods for nodes it checks only within an enclosing expression, run for a visitor supplied
 *  by API code. The visitors here are proxies implementing only what the interface leaves abstract, as a
 *  minimal user visitor would; the nodes given to an expression visitor are proxies too, as the visitor does
 *  not look into them. */
public class VisitorMisuseApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private final SMT.Configuration config = new SMT.Configuration();

    /** A proxy implementing the interface: its default methods run, and every other method is the handler's */
    @SuppressWarnings("unchecked")
    static <T> T visitor(Class<T> c, InvocationHandler abstractMethods) {
        return (T) Proxy.newProxyInstance(c.getClassLoader(), new Class<?>[] { c }, (proxy, method, args) ->
                method.isDefault() ? InvocationHandler.invokeDefault(proxy, method, args)
                        : abstractMethods.invoke(proxy, method, args));
    }

    /** A node of the given type with no position; any other use of it fails the test */
    static Object node(Class<?> c) {
        return Proxy.newProxyInstance(c.getClassLoader(), new Class<?>[] { c }, (proxy, method, args) -> {
            if (method.getName().equals("pos")) return null;
            if (method.getName().equals("toString")) return "a " + c.getSimpleName();
            throw new AssertionError("the visitor used the node: " + method);
        });
    }

    /** The exception that the visit method gives for a node of its parameter's type, or null */
    static IVisitor.VisitorException visitFails(Object visitor, Method m) throws Exception {
        try {
            m.invoke(visitor, node(m.getParameterTypes()[0]));
            return null;
        } catch (InvocationTargetException e) {
            if (e.getCause() instanceof IVisitor.VisitorException v) return v;
            throw e;
        }
    }

    private ICommand parse(String text) throws Exception {
        IParser p = config.smtFactory.createParser(config, config.smtFactory.createSource(text, null));
        ICommand c = p.parseCommand();
        Assert.assertNotNull(text, c);
        Assert.assertFalse(text, p.commandHasError());
        return c;
    }

    /** A visitor that handles only visit(ICommand) gets every kind of command there, through the kind's own
     *  default visit method */
    @Test
    public void everyCommandKindDefaultsToVisitCommand() throws Exception {
        List<ICommand> commands = new ArrayList<>();
        for (String text : new String[] {
                "(assert true)", "(check-sat)", "(check-sat-assuming (true))", "(declare-const c Int)",
                "(declare-datatype D ((d)))", "(declare-datatypes ((L 0)) (((nil))))", "(declare-fun f () Int)",
                "(declare-sort U 0)", "(declare-sort-parameter P)", "(define-const k Int 1)",
                "(define-fun g () Int 1)", "(define-fun-rec h () Int 1)", "(define-funs-rec ((e () Int)) (1))",
                "(define-sort S () Int)", "(echo \"x\")", "(exit)", "(get-assertions)", "(get-assignment)",
                "(get-info :name)", "(get-model)", "(get-option :produce-models)", "(get-proof)",
                "(get-unsat-assumptions)", "(get-unsat-core)", "(get-value (1))", "(pop 1)", "(push 1)",
                "(reset)", "(reset-assertions)", "(set-info :source |s|)", "(set-logic ALL)",
                "(set-option :produce-models true)" }) {
            commands.add(parse(text));
        }
        commands.add(config.commandFactory.comment("a comment"));

        Set<String> defaultsRun = new TreeSet<>();
        List<ICommand> visited = new ArrayList<>();
        @SuppressWarnings("unchecked")
        IVisitor<String> v = (IVisitor<String>) Proxy.newProxyInstance(IVisitor.class.getClassLoader(),
                new Class<?>[] { IVisitor.class }, (proxy, method, args) -> {
                    if (method.isDefault()) {
                        defaultsRun.add(method.getParameterTypes()[0].getSimpleName());
                        return InvocationHandler.invokeDefault(proxy, method, args);
                    }
                    if (method.getName().equals("visit") && method.getParameterTypes()[0] == ICommand.class) {
                        visited.add((ICommand) args[0]);
                        return "a command";
                    }
                    throw new AssertionError("not a command visit: " + method);
                });
        for (ICommand c : commands) {
            Assert.assertEquals(c.toString(), "a command", c.accept(v));
        }
        Assert.assertEquals(commands, visited);

        // every command kind's default ran: the list above has them all
        Set<String> defaults = new TreeSet<>();
        for (Method m : IVisitor.class.getDeclaredMethods()) {
            Class<?> p = m.getParameterCount() == 1 ? m.getParameterTypes()[0] : null;
            if (m.isDefault() && m.getName().equals("visit") && p != null && p.getEnclosingClass() == ICommand.class) {
                defaults.add(p.getSimpleName());
            }
        }
        Assert.assertEquals(33, defaults.size());
        Assert.assertEquals(defaults, defaultsRun);
    }

    /** An expression visitor given what is not part of an expression reports an internal error */
    @Test
    public void anExpressionVisitorRefusesWhatIsNotAnExpression() throws Exception {
        IVisitor.IExprVisitor<String> v = visitor(IVisitor.IExprVisitor.class, (proxy, method, args) -> {
            throw new AssertionError("an expression visit: " + method);
        });
        Map<String,String> messages = new LinkedHashMap<>();
        for (Method m : IVisitor.IExprVisitor.class.getDeclaredMethods()) {
            if (!m.isDefault()) continue;
            IVisitor.VisitorException e = visitFails(v, m);
            Assert.assertNotNull(m.toString(), e);
            Assert.assertNull(e.pos());
            messages.put(m.getParameterTypes()[0].getSimpleName(), e.getMessage());
        }
        Assert.assertEquals(20, messages.size());
        for (Map.Entry<String,String> m : messages.entrySet()) {
            String kind = m.getKey();
            String what = kind.equals("IAttribute") ? "an attribute" : kind.equals("IScript") ? "a script"
                    : kind.equals("ICommand") ? "a command" : kind.equals("ILogic") ? "a logic"
                    : kind.equals("ITheory") ? "a theory" : kind.equals("ISeq") ? "an s-expression"
                    : List.of("IFamily", "IAbbreviation", "IApplication", "IFcnSort", "IParameter").contains(kind) ? "a sort"
                    : "a response";
            Assert.assertEquals(kind, "INTERNAL ERROR: " + what + " is not an expression", m.getValue());
        }
    }

    /** The type checker, used as a visitor by API code, refuses the nodes it checks only within their enclosing
     *  expression, and those it does not check at all */
    @Test
    public void theTypeCheckerRefusesWhatItChecksOnlyInContext() throws Exception {
        TypeChecker tc = new TypeChecker(new SymbolTable(config));
        Map<Class<?>,String> expected = new LinkedHashMap<>();
        expected.put(IExpr.IBinding.class, "a let binding is checked only within its enclosing expression");
        expected.put(ISort.IDatatype.class, "a datatype is checked only within its enclosing expression");
        expected.put(IExpr.ISortDeclaration.class, "a sort declaration is checked only within its enclosing expression");
        expected.put(IExpr.ISelector.class, "a selector is checked only within its enclosing expression");
        expected.put(IExpr.IConstructor.class, "a constructor is checked only within its enclosing expression");
        expected.put(IExpr.IDeclaration.class, "a sorted-variable declaration is checked only within its enclosing expression");
        expected.put(IExpr.IFunctionDeclaration.class, "a function declaration is checked only within its enclosing expression");
        expected.put(IExpr.IMatchCase.class, "a match case is checked only within its enclosing expression");
        expected.put(IExpr.IPattern.class, "a pattern is checked only within its enclosing expression");
        expected.put(IExpr.IKeyword.class, "a keyword is not type-checked");
        expected.put(ISort.IFamily.class, "a sort family is not type-checked");
        expected.put(ISort.IAbbreviation.class, "a sort abbreviation is not type-checked");
        for (Map.Entry<Class<?>,String> x : expected.entrySet()) {
            IVisitor.VisitorException e = visitFails(tc, TypeChecker.class.getMethod("visit", x.getKey()));
            Assert.assertNotNull(x.getKey().getSimpleName(), e);
            Assert.assertEquals(x.getKey().getSimpleName(), "INTERNAL ERROR: " + x.getValue(), e.getMessage());
        }
        Assert.assertTrue("a refused node is not an error of the check", tc.result.isEmpty());
    }
}
