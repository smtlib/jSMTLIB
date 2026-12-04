/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.util.List;
import java.util.Map;

import org.smtlib.IExpr.IConstructor;
import org.smtlib.IExpr.IIdentifier;
import org.smtlib.IExpr.INumeral;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.IPos.IPosable;

/** The interface for an SMT-LIB concept of a Sort. Two kinds of things are modeled here.
 * <P>
 * First, a definition of a Sort, modeled by ISort.IDefinition. There are these kinds of 
 * definitions:
 * <UL>
 * <LI> an ISort.IFamily, which defines a new sort symbol of a given arity
 * <LI> an ISort.IAbbreviation, which defines a (possibly parameterized) abbreviation for a sort expression.
 * <LI> an ISort.IParameter, which defines a sort name used as a parameter in an abbreviation definition
 * <LI> an ISort.IDatatype - a datatype sort
 * <LI> The ISort.ErrorDefinition class, which is used as a definition place holder for ill-formed definitions, to avoid excessive redundant errors
 * </UL>
 * Second, Sort expressions themselves, modeled by ISort:
 * <UL>
 * <LI>A ISort.IApplication, which is the application of an IDefinition to the appropriate number
 * (possibly 0) of Sort expressions
 * <LI>A ISort.IParameter, which is a simple symbol designating the parameter of a parameterized abbreviation
 * <LI>A ISort.IFcnSort, an expression designating a function sort.
 * </UL>
 */
public interface ISort extends INode, IPosable {

    /** Structural equality after expansion of abbreviations (an alias and its literal
     *  expansion are equal), but without any substitution of free parameters. The general-
     *  purpose equality method -- use this unless a caller specifically needs a
     *  narrower comparison below.
     *  @see #equalsNoExpand(ISort) */
    //@ pure
    @Override
    boolean equals(Object o);

    /** Returns true if the receiver designates the Bool pre-defined Sort. */
    //@ pure
    boolean isBool();

    /** Expands all abbreviations */
    //@ pure
    ISort expand();

    /** Returns a new sort with any parameters substituted */
    //@ pure
    ISort substitute(java.util.Map<IParameter,ISort> map);

    /** Raw structural comparison, deliberately without abbreviation expansion or parameter
     *  substitution -- so a user-defined alias and its expansion, which {@link
     *  #equals(Object)} treats as equal, are NOT equal here. Used internally as {@link
     *  #equals(Object)}'s own building block (expand both sides first, then compare
     *  structurally with this), and directly by any caller that specifically wants the
     *  literal, as-declared shape rather than the expanded one, e.g. {@code
     *  Logic.checkArraySort()}, which checks an array sort's declared shape against a fixed
     *  set of allowed sorts without expanding through an alias first. */
    //@ pure
    boolean equalsNoExpand(ISort sort);

    /** A super-interface for definitions of new sort ids.
     */
    static public interface IDefinition extends INode, IPosable {
        /** The identifier for the sort symbol */
        //@ pure
        IIdentifier identifier();

        /** A new sort expression that results from applying the sort symbol to a list of sort expressions */
        //@ requires sorts.size() == intArity();
        //@ pure
        ISort eval(List<ISort> sorts);

        /** The arity of the symbol*/
        //@ ensures \result >= 0;
        //@ pure
        int intArity();
    }

    /** Represents an erroneous sort definition; by having an actual IDefinition,
     * redundant cascading errors are suppressed.
     */
    static public interface IErrorDefinition extends IDefinition {
        /** The error message describing why the definition is ill-formed */
        String errorMessage();
        /** The source position of the error */
        IPos errorPos();
    }

    /** This interface represents a new Sort symbol designating either
     * a new Sort (if the arity is 0) or a new parameterized Sort family
     * (if the arity is greater than 0); each new symbol has a (new) name
     * and a non-negative arity.
     */
    static public interface IFamily extends IDefinition {
        /** The unique identifier for this sort symbol */
        @Override
        IIdentifier identifier();

        /** The arity of the sort symbol */
        //@ ensures \result.intValue() >= 0;
        INumeral arity();

        /** Any attributes declared on this sort symbol (e.g. :right-assoc, as on -> in
         * HO-Core.smt2); empty (never null) if there are none. */
        //@ pure
        List<IExpr.IAttribute<?>> attributes();

        /** Whether this sort symbol is declared with the given attribute keyword (e.g. ":right-assoc") */
        //@ pure
        default boolean hasAttribute(String keyword) {
            for (IExpr.IAttribute<?> a : attributes()) {
                if (a.keyword().value().equals(keyword)) return true;
            }
            return false;
        }
    }

    /** This interface represents a new Sort symbol designating an
     * abbreviation for a (possibly parameterized) sort expression.
     */
    static public interface IAbbreviation extends IDefinition {
        /** The identifier of the abbreviation */
        @Override
        IIdentifier identifier();

        /** The list of parameters of the abbreviation (possibly empty, but not null) */
        List<IParameter> parameters();

        /** The sort expression that the abbreviation represents, presumably using the given parameters */
        ISort sortExpression();
    }

    /** The interface for a Sort expression that consists of either
     * an arity 0 sort symbol or a positive-arity symbol with the 
     * appropriate number of arguments.
     */
    static public interface IApplication extends ISort {
        /** The head identifier of the sort expression */
        IIdentifier family();

        /** Returns the ith parameter */
        //@ requires i >= 0 && i < parameters().size();
        ISort param(int i);

        /** Returns the list of parameters */
        List<ISort> parameters();

        /** The definition of the family identifier, valid after the sort expression has been type-checked. */
        IDefinition definition();

        /** Sets and returns the value of definition() for this object to the value that is the argument */
        //@ ensures \result == definition;
        IDefinition definition(IDefinition definition);

        /** True if written in parentheses; (S), with no parameters, is not SMT-LIB but is parsed (with an
         *  error) so that type checking reports it as well */
        default boolean parenthesized() { return !parameters().isEmpty(); }

        /** Expands any head abbreviations, if any; requires definition() to be defined */
        @Override
        ISort expand();

        @Override
        boolean equals(/*@Nullable*/Object o);

        @Override
        boolean equalsNoExpand(ISort sort);
    }

    /** The interface for a sort parameter, as used in sort abbreviations
     * (including in the defining expression).
     */
    static public interface IParameter extends ISort, IDefinition {
        /** The symbol that names the parameter */
        ISymbol symbol();

        @Override
        boolean equals(/*@Nullable*/Object o);

        @Override
        boolean equalsNoExpand(ISort sort);
    }

    /** An interface to represent the Sort of a function; this is
     * not something that can be written as a sort expression in SMT-LIB,
     * but it is convenient to be able to represent the sorts of function
     * ids uniformly with the sorts of other ids.  // FIXME - perhaps we can get around this - IFcnSort
     */
    static public interface IFcnSort extends ISort {
        /** The result sort. */
        ISort resultSort();
        /** The argument sorts, in order. */
        ISort[] argSorts();
    }

    /** The interface for a datatype declaration (used in declare-datatype and declare-datatypes). */
    static public interface IDatatype extends INode, IPosable {
        /** The datatype's constructors. */
        List<IConstructor> constructors();
        /** The sort parameters of a parametric (par) datatype, or null if it is not parametric. */
        /*@ nullable */ List<ISymbol> symbols();
        //@ pure
        @Override
        String toString();
    }

    /** The interface for a Sort-creating factory. */
    static public interface IFactory {
        /** Creates a sort family with the given identifier, arity, and attributes (null or empty if none). */
        IFamily createSortFamily(IIdentifier identifier, INumeral arity, /*@Nullable*/ List<IExpr.IAttribute<?>> attributes);

        /** Creates a parameter for a parameterized sort abbreviation. */
        IParameter createSortParameter(ISymbol symbol);

        /** Creates a sort expression, applying a family to a list of sort arguments;
         * the arity of the identifier in the applicable symbol table must match the number of sort arguments.
         */
        IApplication createSortExpression(IIdentifier sortFamily, ISort... exprs);

        /** Creates a sort expression, applying a family to a list of sort arguments;
         * the arity of the identifier in the applicable symbol table must match the number of sort arguments.
         */
        IApplication createSortExpression(IIdentifier sortFamily, List<ISort> exprs);

        /** Creates a new sort abbreviation. */
        IAbbreviation createSortAbbreviation(IIdentifier identifier, List<IParameter> params, ISort sortExpr);

        /** Creates a function sort. */
        IFcnSort createFcnSort(ISort[] args, ISort result);

        /** Creates an error-placeholder definition (suppresses cascading errors). */
        IErrorDefinition createErrorDefinition(IIdentifier id, IPos pos, String errorMessage);

        /** Returns the Bool sort. */
        IApplication Bool();
    }
}
