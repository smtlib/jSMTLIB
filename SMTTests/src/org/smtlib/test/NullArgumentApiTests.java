package org.smtlib.test;

import java.lang.reflect.Array;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.ParameterizedType;
import java.lang.reflect.Type;
import java.lang.reflect.TypeVariable;
import java.lang.reflect.WildcardType;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.List;
import java.util.Set;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IPos;
import org.smtlib.IResponse;
import org.smtlib.ISort;
import org.smtlib.SMT;
import org.smtlib.sexpr.ISexpr;
import org.smtlib.sexpr.Sexpr;

/** A null argument the API does not allow is rejected when the node is built, with a
 *  NullPointerException or IllegalArgumentException, as is a null element of a list argument (#174);
 *  it is not left to fail later, in printing, type checking or execution. Every method of the four
 *  factories is called with valid arguments, then with each argument in turn null. */
public class NullArgumentApiTests {

    final SMT.Configuration config = new SMT.Configuration();
    final IExpr.IFactory f = config.exprFactory;
    final ISort.IFactory sf = config.sortFactory;
    final ICommand.IFactory cf = config.commandFactory;
    final IResponse.IFactory rf = config.responseFactory;

    /** The arguments documented as nullable: method name and argument count, then argument index */
    static final Set<String> NULLABLE = Set.of(
            "attributedExpr/3/2", "attribute/2/1", "datatype/2/1", "forall/3/2", "exists/3/2",
            "createSortFamily/3/2", "error/2/0", "script/2/0", "script/2/1", "set_info/2/1", "set_option/2/1",
            "createErrorDefinition/3/1");

    /** Valid text for the literal factories that take a String */
    static final java.util.Map<String, String> DIGITS = java.util.Map.of("binary", "01", "hex", "0f", "decimal", "1.5", "numeral", "1", "keyword", ":k");

    /** A valid argument of the given type */
    private Object valid(Type t) {
        if (t instanceof ParameterizedType pt) {
            Class<?> raw = (Class<?>) pt.getRawType();
            if (Collection.class.isAssignableFrom(raw)) {
                List<Object> l = new ArrayList<>();
                l.add(valid(pt.getActualTypeArguments()[0]));
                return l;
            }
            if (raw == IResponse.IPair.class) {
                Type[] a = pt.getActualTypeArguments();
                return rf.pair(valid(a[0]), valid(a[1]));
            }
            return valid(raw);
        }
        if (t instanceof WildcardType w) return valid(w.getUpperBounds()[0]);
        if (t instanceof TypeVariable<?> v) return valid(v.getBounds()[0]);
        Class<?> c = (Class<?>) t;
        if (c.isArray()) {
            Object a = Array.newInstance(c.getComponentType(), 1);
            Array.set(a, 0, valid(c.getComponentType()));
            return a;
        }
        if (c == String.class) return "s";
        if (c == boolean.class || c == Boolean.class) return Boolean.TRUE;
        if (c == int.class) return 1;
        if (c == long.class) return 1L;
        if (c == IExpr.IKeyword.class) return f.keyword(":k");
        if (c == IExpr.INumeral.class || c == IExpr.IIndex.class) return f.numeral(0);
        if (c == IExpr.IStringLiteral.class) return f.unquotedString("s");
        if (c == ISort.IParameter.class) return sf.createSortParameter(f.symbol("X"));
        if (c == ISort.IDatatype.class) return f.datatype(List.of(f.constructor(f.symbol("nil"), List.of())), null);
        if (ISort.class.isAssignableFrom(c)) return sf.Bool();
        if (c == IExpr.IDeclaration.class) return f.declaration(f.symbol("x"), sf.Bool());
        if (c == IExpr.IBinding.class) return f.binding(f.symbol("x"), f.symbol("true"));
        if (c == IExpr.ISelector.class) return f.selector(f.symbol("s"), sf.Bool());
        if (c == IExpr.IConstructor.class) return f.constructor(f.symbol("nil"), List.of());
        if (c == IExpr.ISortDeclaration.class) return f.sortDeclaration(f.symbol("A"), f.numeral(0));
        if (c == IExpr.IFunctionDeclaration.class) return f.functionDeclaration(f.symbol("g"), List.of(), sf.Bool());
        if (c == IExpr.IPattern.class) return f.pattern(f.symbol("nil"), List.of());
        if (c == IExpr.IMatchCase.class) return f.matchCase(f.pattern(f.symbol("nil"), List.of()), f.symbol("true"));
        if (c == IExpr.IAttribute.class) return f.attribute(f.keyword(":k"), f.symbol("v"));
        if (c == ICommand.class) return cf.check_sat();
        if (c == IPos.class) return null;
        if (c == ISexpr.class) return new Sexpr.Seq(List.<ISexpr>of(new Sexpr.Token<>("a")));
        if (c.isAssignableFrom(IExpr.ISymbol.class)) return f.symbol("p");
        throw new IllegalStateException("no valid value for " + t);
    }

    private static Throwable call(Object factory, Method m, Object[] args) {
        try {
            m.invoke(factory, args);
            return null;
        } catch (InvocationTargetException e) {
            return e.getCause();
        } catch (IllegalAccessException e) {
            throw new IllegalStateException(e);
        }
    }

    private void checkFactory(Object factory, Class<?> iface, List<String> problems) {
        for (Method m : iface.getMethods()) {
            if (m.isDefault() || java.lang.reflect.Modifier.isStatic(m.getModifiers())) continue;
            Type[] types = m.getGenericParameterTypes();
            String sig = m.getName() + "/" + types.length;
            Object[] args = new Object[types.length];
            for (int i = 0; i < types.length; i++) args[i] = valid(types[i]);
            if (types.length == 1 && types[0] == String.class && DIGITS.containsKey(m.getName())) args[0] = DIGITS.get(m.getName());
            Throwable base = call(factory, m, args);
            if (base != null) {
                problems.add(sig + ": valid arguments rejected: " + base);
                continue;
            }
            for (int i = 0; i < types.length; i++) {
                if (types[i] instanceof Class<?> c && c.isPrimitive()) continue;
                Object saved = args[i];
                if (!NULLABLE.contains(sig + "/" + i) && saved != null) {
                    args[i] = null;
                    expectRejected(factory, m, args, sig + " null argument " + i, problems);
                }
                if (saved instanceof List<?> l) {
                    List<Object> withNull = new ArrayList<>(l);
                    withNull.set(0, null);
                    args[i] = withNull;
                    expectRejected(factory, m, args, sig + " null element of argument " + i, problems);
                } else if (saved != null && saved.getClass().isArray()) {
                    Object a = Array.newInstance(saved.getClass().getComponentType(), 1);
                    args[i] = a;
                    expectRejected(factory, m, args, sig + " null element of argument " + i, problems);
                }
                args[i] = saved;
            }
        }
    }

    private static void expectRejected(Object factory, Method m, Object[] args, String what, List<String> problems) {
        Throwable t = call(factory, m, args);
        if (!(t instanceof NullPointerException || t instanceof IllegalArgumentException)) {
            problems.add(what + ": " + (t == null ? "accepted" : t.toString()));
        }
    }

    @Test
    public void factoriesRejectNulls() {
        List<String> problems = new ArrayList<>();
        checkFactory(f, IExpr.IFactory.class, problems);
        checkFactory(sf, ISort.IFactory.class, problems);
        checkFactory(cf, ICommand.IFactory.class, problems);
        checkFactory(rf, IResponse.IFactory.class, problems);
        problems.sort(null);
        Assert.assertEquals(String.join("\n", problems), 0, problems.size());
    }

    /** The documented nullable arguments are accepted */
    @Test
    public void nullablesAccepted() {
        Assert.assertNotNull(f.attributedExpr(f.symbol("p"), f.keyword(":k"), null));
        Assert.assertNotNull(f.datatype(Arrays.asList(f.constructor(f.symbol("nil"), List.of())), null));
        Assert.assertNotNull(cf.set_option(f.keyword(":k"), null));
        Assert.assertNotNull(cf.script(null, null));
        Assert.assertNotNull(rf.error(null, "m"));
    }
}
