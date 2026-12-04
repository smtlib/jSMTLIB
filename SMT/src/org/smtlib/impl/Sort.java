/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.impl;

import java.util.*;

import org.smtlib.IExpr.IIdentifier;
import org.smtlib.IExpr.INumeral;
import org.smtlib.*;
import org.smtlib.impl.SMTExpr.Numeral;
import org.smtlib.impl.SMTExpr.Symbol;

/** This class implements the abstract ISort interface */
public abstract class Sort extends Pos.Printable implements ISort {

    /** Constructor for subclasses */
    protected Sort() {}

    /** Returns true iff the receiver is a Sort expression designating the pre-defined Bool sort */
    @Override
    public boolean isBool() {
        if (this == Bool) return true;
        ISort e = expand(); // an alias, possibly of an alias, of Bool
        return (e instanceof IApplication) && Bool.family().equals(((IApplication)e).family());
    }

    /** Returns the pre-defined Bool sort */
    static public ISort.IApplication Bool() {
        return Bool;
    }

    /** Concrete syntax for the pre-defined Bool sort */
    static final private String BOOL = "Bool";

    /** A cached instance of the pre-defined Bool sort */
    static final private Sort.Application Bool = new Sort.Application(new Symbol(BOOL), new LinkedList<ISort>());
    static {
        // Application.equals()/expand() require definition() to be set (as symTable-driven
        // sort resolution normally does via Family.eval()); without this, comparing this
        // singleton against a distinct (non-identical) Bool instance NPEs inside expand().
        Bool.definition(new Sort.Family(new Symbol(BOOL), new Numeral(0), null));
    }

    /** Represents a new sort symbol, with a given identifier and arity */
    static public class Family extends Pos.Printable implements IFamily {
        /** The sort's name. */
        protected IIdentifier identifier;
        /** The number of sort parameters. */
        protected INumeral arity;
        /** The attributes, or null if none. */
        protected List<IExpr.IAttribute<?>> attributes;
        /** Creates a sort family with the given identifier, arity, and attributes (null or empty if none). */
        public Family(IIdentifier identifier, INumeral arity, /*@Nullable*/ List<IExpr.IAttribute<?>> attributes) {
            this.identifier = identifier;
            this.arity = arity;
            this.attributes = attributes == null ? Collections.<IExpr.IAttribute<?>>emptyList() : attributes;
        }
        @Override
        public IIdentifier identifier() { return identifier; }

        @Override
        public INumeral arity() { return arity; }

        @Override
        public List<IExpr.IAttribute<?>> attributes() { return attributes; }

        @Override
        public int intArity() { return arity().intValue(); }

        @Override
        public IApplication eval(List<ISort> sorts) {
            if (sorts.size() != arity().intValue()) {
                throw new SMT.InternalException("Incorrect number of arguments: " + sorts.size() + "vs. " +  arity().intValue());
            }
            Application e = new Application(this.identifier(),sorts);
            e.definition(this);
            return e;
        }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof IFamily)) return false;
            // By name and arity: one scope declares a sort name at most once, so families that
            // match yet differ come only from different scopes (e.g. redeclared after a pop)
            IFamily f = (IFamily)o;
            return identifier().equals(f.identifier()) && intArity() == f.intArity();
        }

        @Override
        public int hashCode() {
            return identifier.hashCode();
        }

        @Override
        public </*@Nullable*/T> /*@Nullable*/T accept(IVisitor</*@Nullable*/T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Implements a Sort abbreviation (parameterized definition, possibly with no parameters) */
    static public class Abbreviation extends Pos.Printable implements IAbbreviation {

        /** The abbreviation's name. */
        protected IIdentifier identifier;
        /** The parameters, in order. */
        protected List<IParameter> parameters;
        /** The sort the abbreviation stands for. */
        protected ISort sortExpression;

        /** Creates a sort abbreviation with the given identifier, parameter list, and defining expression. */
        public Abbreviation(IIdentifier identifier, List<IParameter> parameters, ISort sortExpression) {
            this.identifier = identifier;
            this.parameters = parameters;
            this.sortExpression = sortExpression;
        }

        @Override
        public IIdentifier identifier() { return identifier; }

        @Override
        public List<IParameter> parameters() { return parameters; }

        @Override
        public ISort sortExpression() { return sortExpression; }

        @Override
        public int intArity() { return parameters().size(); }

        @Override
        public ISort eval(List<ISort> sorts) {
            if (sorts.size() != parameters().size()) {
                throw new SMT.InternalException("Incorrect number of arguments: " + sorts.size() + " instead of " + parameters().size());
            }
            Map<IParameter,ISort> map = new HashMap<IParameter,ISort>();
            int i = 0;
            for (IParameter p: parameters) {
                if (map.put(p,sorts.get(i))!=null) {
                    throw new SMT.InternalException("Duplicate parameter: " + p);
                }
                i++;
            }
            return sortExpression.substitute(map);
        }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof IAbbreviation)) return false;
            IAbbreviation a = (IAbbreviation)o;
            return identifier().equals(a.identifier())
                    && parameters().equals(a.parameters())
                    && sortExpression().equals(a.sortExpression());
        }

        @Override
        public int hashCode() {
            return java.util.Objects.hash(identifier(), parameters(), sortExpression());
        }

        @Override
        public </*@Nullable*/T> /*@Nullable*/T accept(IVisitor</*@Nullable*/T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Represents a sort expression consisting of a sort symbol or sort abbreviation symbol applied to a
     * corresponding number of sort arguments 
     */
    static public class Application extends Sort implements IApplication {
        /** The sort family's name. */
        protected IIdentifier sortID;
        /** The sort arguments, in order. */
        protected List<ISort> sortParameters;

        /** Reference to definition; filled in during type-checking */
        protected ISort.IDefinition definition;

        /** Cached value for expanded() */
        protected ISort expanded = null;

        /** Whether the sort was written as (S), in parentheses with no parameters */
        protected boolean emptyParentheses = false;

        /** Creates a sort application from a sort identifier and a list of sort arguments. */
        public Application(IIdentifier sortID, List<ISort> sortParameters) {
            this.sortID = sortID;
            this.sortParameters = sortParameters;
        }

        /** Creates a sort application that is written in parentheses even if it has no parameters, as (S) */
        public Application(IIdentifier sortID, List<ISort> sortParameters, boolean parenthesized) {
            this(sortID, sortParameters);
            this.emptyParentheses = parenthesized && sortParameters.isEmpty();
        }

        @Override
        public boolean parenthesized() { return emptyParentheses || !sortParameters.isEmpty(); }

        /** Creates a sort application from a sort identifier and a varargs array of sort arguments. */
        public Application(IIdentifier sortID, ISort... sortParameters) {
            this.sortID = sortID;
            this.sortParameters = Arrays.asList(sortParameters);
        }

        @Override
        public IIdentifier family() { return sortID; }

        @Override
        public ISort param(int i) { return sortParameters.get(i); }

        @Override
        public List<ISort> parameters() { return sortParameters; }

        @Override
        public IDefinition definition() { return definition; }

        @Override
        public IDefinition definition(IDefinition definition) {
            this.definition = definition;
            return definition;
        }

        @Override
        public ISort expand() {
            // Note we could call definition().eval(sortParameters) always, but that 
            // creates a duplicate object in Family.eval

            if (expanded == null) {
                ISort ss = this;
                while (ss instanceof Application) {
                    Application app = (Application)ss;
                    // A flat application of a 2-ary :right-assoc family, e.g. (-> A B C), is
                    // sugar for the right-nested (-> A (-> B C)). TypeChecker folds it when it
                    // checks the sort, but the flat AST node is what some commands keep (e.g.
                    // declare-fun's cmd.resultSort()), so it is folded here too; TypeChecker
                    // attaches the family to the flat node for this.
                    if (app.definition() instanceof IFamily && ((IFamily)app.definition()).hasAttribute(":right-assoc")
                            && app.parameters().size() > 2) {
                        IFamily fam = (IFamily)app.definition();
                        List<ISort> params = app.parameters();
                        ISort result = params.get(params.size() - 1);
                        for (int i = params.size() - 2; i >= 0; i--) {
                            List<ISort> pair = new LinkedList<ISort>();
                            pair.add(params.get(i));
                            pair.add(result);
                            Application step = new Application(app.family(), pair);
                            step.definition(fam);
                            result = step;
                        }
                        return result.expand();
                    }
                    if (app.definition() instanceof IFamily) {
                        ss = app.withExpandedParameters();
                        break;
                    }
                    // Not yet resolved by the type checker: nothing to expand it by, and nothing
                    // to cache, since a definition may still be attached (#141)
                    if (app.definition() == null) return app.withExpandedParameters();
                    // app, not this: for an alias of an alias, ss is now the inner alias
                    ss = app.definition().eval(app.parameters());
                }
                expanded = ss;
            }
            return expanded;
        }

        /** This application, or, if expanding its parameters changes any, a copy with them expanded */
        private Application withExpandedParameters() {
            List<ISort> params = new LinkedList<ISort>();
            boolean changed = false;
            for (ISort p: sortParameters) {
                ISort e = p.expand();
                params.add(e);
                changed |= e != p;
            }
            if (!changed) return this;
            Application e = new Application(sortID, params);
            e.definition(definition);
            return e;
        }

        @Override
        public boolean equals(Object sort) {
            if (this == sort) return true;
            if (!(sort instanceof ISort)) return false;
            return expand().equalsNoExpand( ((ISort)sort).expand());
        }

        @Override
        public boolean equalsNoExpand(ISort sort) {
            if (this == sort) return true;
            if (!(sort instanceof IApplication)) return false;
            IApplication esort = (IApplication)sort;
            if (esort.family().equals(this.family())) {
                // Different arities (an ill-sorted application, such as (Array Int)) are not equal
                if (esort.parameters().size() != this.parameters().size()) return false;
                int i = 0;
                for (ISort p: this.parameters()) {
                    if (!p.equalsNoExpand(esort.param(i++))) return false;
                }
                return true;
            } else {
                return false;
            }
        }

        @Override
        public int hashCode() {
            // Must mirror equals(), which expands abbreviations before comparing (a
            // user-defined alias and its literal expansion are .equals()) -- computing
            // this directly from the unexpanded sortID/sortParameters instead violates the
            // equals/hashCode contract for exactly that case. expand() returns this
            // unchanged (identity) once there's nothing left to expand (e.g. an ordinary,
            // non-abbreviation family), which is the base case below; expand()'s own
            // caching keeps the recursion cheap.
            ISort e = expand();
            if (e != this) return e.hashCode();
            int hash = sortID.hashCode();
            for (ISort s: sortParameters) {
                hash += s.hashCode();
            }
            return hash;
        }

        @Override
        public ISort substitute(Map<IParameter,ISort> map) {
            IIdentifier id = family();
            List<ISort> params = new LinkedList<ISort>();
            for (ISort s: sortParameters) {
                params.add(s.substitute(map));
            }
            // A sort name that stands for a sort parameter (declare-sort-parameter) is substituted as it
            ISort expanded = expand();
            if (expanded instanceof IParameter) return expanded.substitute(map);
            Application e = new Application(id,params);
            e.definition(this.definition());
            return e;
        }

        @Override
        public </*@Nullable*/T> /*@Nullable*/T accept(IVisitor</*@Nullable*/T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Represents the class of the sort of a function symbol.  This is not a 
     * sort that can be expressed in SMT-LIB sort grammar, except implicitly 
     * when function ids are defined in define-fun and declare-fun
     * commands and in theory definitions.
     */
    static public class FcnSort extends Sort implements IFcnSort {
        /** An empty argument list. */
        static protected final ISort[] noargs = new ISort[0];
        /** The result sort. */
        protected ISort resultSort;
        /** The argument sorts, in order. */
        protected ISort[] argSorts;

        /** Creates a function sort with the given argument sorts and result sort. */
        public FcnSort(ISort[] argSorts, ISort resultSort) {
            this.argSorts = argSorts;
            this.resultSort = resultSort;
        }

        /** Creates a zero-argument (nullary) function sort with the given result sort. */
        public FcnSort(ISort resultSort) {
            this.argSorts = noargs;
            this.resultSort = resultSort;
        }

        @Override
        public ISort expand() { return this; } // TODO: Fix this?

        @Override
        public ISort resultSort() { return resultSort; }

        @Override
        public ISort[] argSorts() { return argSorts; }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof IFcnSort)) return false;
            IFcnSort fs = (IFcnSort)o;
            if (!(fs.resultSort().equals(resultSort))) return false;
            if (fs.argSorts().length != argSorts.length) return false;
            for (int i=0; i<argSorts.length; ++i) {
                if (!(fs.argSorts()[i].equals(argSorts[i]))) return false;
            }
            return true;
        }

        @Override
        public boolean equalsNoExpand(ISort sort) {
            if (this == sort) return true;
            if (!(sort instanceof IFcnSort)) return false;
            IFcnSort fs = (IFcnSort)sort;
            if (!(fs.resultSort().equals(resultSort))) return false;
            if (fs.argSorts().length != argSorts.length) return false;
            for (int i=0; i<argSorts.length; ++i) {
                if (!(fs.argSorts()[i].equalsNoExpand(argSorts[i]))) return false;
            }
            return true;
        }

        @Override
        public int hashCode() {
            int hash = resultSort.hashCode();
            for (ISort s: argSorts) {
                hash += s.hashCode();
            }
            return hash;
        }

        @Override
        public ISort substitute(Map<IParameter, ISort> map) {
            // Actually, do not expect a FcnSort to have any substitutable parameters
            ISort newResult = resultSort.substitute(map);
            ISort[] newArgs = new ISort[argSorts.length];
            for (int i = 0; i<argSorts.length; ++i) {
                newArgs[i] = ((Sort)argSorts[i]).substitute(map);
            }
            return new FcnSort(newArgs,newResult);
        }

        @Override
        public </*@Nullable*/T> /*@Nullable*/T accept(IVisitor</*@Nullable*/T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Represents a Sort parameter, such as in either the parameter list or the expression of a Sort abbreviation */
    static public final class Parameter extends Sort implements IParameter {
        /** The parameter's name. */
        protected IExpr.ISymbol symbol;

        /** Creates a sort parameter for the given symbol name. */
        public Parameter(IExpr.ISymbol symbol) {
            this.symbol = symbol;
            setPos(symbol.pos());
        }

        @Override
        public IExpr.ISymbol symbol() { return symbol; }

        @Override
        public ISort substitute(Map<IParameter,ISort> map) {
            ISort s = map.get(this);
            return s == null ? this : s;
        }

        @Override
        public ISort expand() { return this; } // TODO: Fix this?

        @Override
        public boolean equals(Object o) {
            // Parameters are equal only under object equality (a use of this parameter counts as it)
            // Two parameters with the same name in different scopes are not equal
            return this == declared(o);
        }

        @Override
        public boolean equalsNoExpand(ISort sort) {
            return this == declared(sort);
        }

        /** The parameter that o uses, if o is a use of one (#231); else o */
        static Object declared(Object o) {
            return o instanceof ParameterUse u ? u.declared : o;
        }

        @Override
        public int hashCode() {
            return System.identityHashCode(this);
        }

        @Override
        public </*@Nullable*/T> /*@Nullable*/T accept(IVisitor</*@Nullable*/T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }

        @Override
        public IIdentifier identifier() {
            return symbol;
        }

        @Override
        public ISort eval(List<ISort> sorts) {
            // Do nothing to evaluate a parameter that does not have arguments
            if (!sorts.isEmpty()) throw new SMT.InternalException("May not call eval on an IParameter with arguments");
            return this;
        }

        @Override
        public int intArity() {
            return 0;
        }
    }

    /** A use of a sort parameter (#231): it has the symbol written at the use, and so the use's position,
     *  linked to the parameter's own symbol; in every other respect (equality, hashing, substitution) it is
     *  the parameter it uses */
    static public final class ParameterUse extends Sort implements IParameter {
        final Parameter declared;
        private final IExpr.ISymbol symbol;

        /** A use, written as the given symbol, of the given parameter */
        public ParameterUse(Parameter declared, IExpr.ISymbol symbol) {
            this.declared = declared;
            this.symbol = symbol;
            setPos(symbol.pos());
            symbol.setDeclaration(declared.symbol());
        }

        /** The parameter used */
        public Parameter declared() { return declared; }

        @Override
        public IExpr.ISymbol symbol() { return symbol; }

        @Override
        public ISort substitute(Map<IParameter,ISort> map) {
            ISort s = map.get(declared);
            return s == null ? this : s;
        }

        @Override
        public ISort expand() { return this; }

        @Override
        public boolean equals(Object o) {
            return declared == Parameter.declared(o);
        }

        @Override
        public boolean equalsNoExpand(ISort sort) {
            return declared == Parameter.declared(sort);
        }

        @Override
        public int hashCode() {
            return System.identityHashCode(declared);
        }

        @Override
        public </*@Nullable*/T> /*@Nullable*/T accept(IVisitor</*@Nullable*/T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }

        @Override
        public IIdentifier identifier() { return declared.identifier(); }

        @Override
        public ISort eval(List<ISort> sorts) { return declared.eval(sorts); }

        @Override
        public int intArity() { return 0; }
    }

    /** A placeholder sort definition used when a sort declaration is ill-formed, to suppress cascading errors. */
    static public final class ErrorDefinition extends Pos.Printable implements ISort.IErrorDefinition {
        /** The identifier whose declaration was ill-formed. */
        protected IIdentifier id;
        /** The error message. */
        protected String error;

        /** Creates an error placeholder for the given identifier, source position, and error message. */
        public ErrorDefinition(IIdentifier id, IPos pos, String error) {
            this.id = id;
            this.error = error;
            setPos(pos);
        }

        @Override public String errorMessage() { return error; }
        @Override public IPos errorPos() { return pos(); }
        @Override public IIdentifier identifier() { return id; }
        @Override public ISort eval(List<ISort> sorts) { return null; }
        @Override public int intArity() { return 0; }

        @Override
        public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            return null;
        }
    }

}
