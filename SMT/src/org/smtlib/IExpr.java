/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.util.List;

import org.smtlib.IExpr.IDeclaration;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.IPos.IPosable;
import org.smtlib.sexpr.ISexpr;

/** This interface represents the functionality for any class implementing an SMT-LIB term or formula.
 *  <p>
 *  Equality of nodes (expressions, sorts, commands, tokens) is identity (#187). Compare content with
 *  {@link Content} (identifiers, symbols, keywords, literals; {@link Content#name} keys maps by name) and
 *  {@link ISort#sameSort}; these ignore positions, tokens and trivia. */
public interface IExpr extends INode, IPosable, IAttributeValue {

    default boolean isError() { return false; }

    /** The sort computed for this expression by the type checker, or null if not yet (or never) computed. */
    /*@Nullable*/ ISort sort();
    /** Records the sort computed for this expression by the type checker. */
    void setSort(/*@Nullable*/ ISort sort);


    /** The interface defining the factory type for producing objects of various subtypes of IExpr;
     * the IPos argument is an optional argument giving information about the textual position of an expression.
     *  A value that no SMT-LIB literal can denote is not constructible: the literal methods throw
     *  IllegalArgumentException for it (#174). */
    static public interface IFactory {
        /** Creates an INumeral object; the argument must be a string of digits. */
        INumeral numeral(String v);
        /** Creates an INumeral object; the argument must be non-negative. */
        //@ requires v >= 0;
        INumeral numeral(long v);
        /** Creates an IDecimal object from a non-negative java.math.BigDecimal string (e.g. 1.5, 5, 5E3); it prints with a decimal point. */
        IDecimal decimal(String v);
        /** Creates an IStringLiteral from a pure character string with no SMT-LIB escapes or enclosing quotes. */
        IStringLiteral unquotedString(String v);
        /** Creates an IStringLiteral from a string that is SMT-LIB escaped with enclosing quotes. */
        IStringLiteral quotedString(String v);
        /** Creates an IKeyword object from a canonical string representation. */
        IKeyword keyword(String v);
        /** Creates an IBinaryLiteral from a string of 0 and 1 digits. */
        IBinaryLiteral binary(String v);
        /** Creates an IHexLiteral object from a string of hex digits (either case). */
        IHexLiteral hex(String v);
        /** Creates an ISymbol object from a canonical String representation of the symbol. */
        ISymbol symbol(String v);
        /** Creates an attribute with just a keyword and no attribute value. */
        IAttribute<?> attribute(IKeyword k);
        /** Creates an attribute with a keyword and a value. */
        <T extends IAttributeValue> IAttribute<T> attribute(IKeyword k, T value);
        /** Creates a logic definition, (logic name attributes...), as the parser makes one for a logic
         *  without a class of its own (#163 item 3) */
        ILogic logic(ISymbol name, java.util.Collection<IAttribute<?>> attributes);
        /** Creates a theory definition, (theory name attributes...) (#163 item 3) */
        ITheory theory(ISymbol name, java.util.Collection<IAttribute<?>> attributes);
        /** Creates an attributed expression (an expression with a positive number of attributes). */
        //@ requires attributes.size() > 0;
        IAttributedExpr attributedExpr(IExpr e, List<IAttribute<?>> attributes);
        /** Creates an attributed expression with just one attribute. */
        <T extends IAttributeValue> IAttributedExpr attributedExpr(IExpr e, IKeyword key, /*@Nullable*/T value);
        /** Creates the value of a {@code :pattern} attribute: the given terms as one (multi-)pattern. */
        IPatternTerms patternTerms(List<IExpr> terms);
        /** Creates a function expression (perhaps with an empty argument list). */
        IFcnExpr fcn(IQualifiedIdentifier id, List<IExpr> args);
        /** Creates a function expression (perhaps with an empty argument list). */
        IFcnExpr fcn(IQualifiedIdentifier id, IExpr... args);
        /** Creates a parameterized identifier from a symbol and a non-empty list of indices (each INumeral or ISymbol). */
        //@ requires indices.size() > 0;
        IParameterizedIdentifier id(ISymbol symbol, List<IIndex> indices);
        /** Creates an 'as' identifier from an identifier and a sort qualifier. */
        IAsIdentifier id(IIdentifier identifier, ISort qualifier);
        /** Creates a Let expression. */
        //@ requires bindings.size() > 0;
        ILet let(List<IBinding> bindings, IExpr e);
        /** Creates a binding for a Let expression. */
        IBinding binding(ISymbol symbol, IExpr expr);
        /** Creates a parameter declaration. */
        IDeclaration declaration(ISymbol symbol, ISort sort);
        /** Creates a Forall expression. */
        //@ requires params.size() > 0;
        IForall forall(List<IDeclaration> params, IExpr e);
        /** Creates a Forall expression with trigger patterns: each element of patterns is a
         *  separate single-term pattern, emitted as {@code :pattern (p)}. */
        //@ requires params.size() > 0;
        IForall forall(List<IDeclaration> params, IExpr e, List<IExpr> patterns);
        /** Creates an Exists expression. */
        //@ requires params.size() > 0;
        IExists exists(List<IDeclaration> params, IExpr e);
        /** Creates an Exists expression with trigger patterns: each element of patterns is a
         *  separate single-term pattern, emitted as {@code :pattern (p)}. */
        //@ requires params.size() > 0;
        IExists exists(List<IDeclaration> params, IExpr e, List<IExpr> patterns);

        /** Creates a Lambda expression (SMT-LIB 2.7ff, HO-Core theory). */
        //@ requires params.size() > 0;
        ILambda lambda(List<IDeclaration> params, IExpr e);

        /** Creates an error expression. */
        IError error(String text);

        /** Creates a sort declaration (symbol + arity) for use in declare-datatype(s). */
        ISortDeclaration sortDeclaration(ISymbol symbol, INumeral arity);
        /** Creates a selector declaration. */
        ISelector selector(ISymbol symbol, ISort sort);
        /** Creates a constructor declaration. */
        IConstructor constructor(ISymbol symbol, List<ISelector> selectors);
        /** Creates a datatype declaration; symbols is non-null only for parametric (par) forms. */
        ISort.IDatatype datatype(List<IConstructor> constructors, /*@nullable*/ List<ISymbol> symbols);
        /** Creates a function declaration (used in define-funs-rec). */
        IFunctionDeclaration functionDeclaration(ISymbol symbol, List<IDeclaration> parameters, ISort sort);

        /** Creates a match pattern. */
        IPattern pattern(ISymbol constructor, List<ISymbol> params);
        /** Creates a single match case. */
        IMatchCase matchCase(IPattern pattern, IExpr body);
        /** Creates a match expression. */
        IMatch match(IExpr expr, List<IMatchCase> cases);

    }

    /** This interface represents all literal (explicit constant) expressions. */
    static public interface ILiteral extends IExpr, IAttributeValue {
    }

    /** Marker interface for the index types in a parameterized identifier: INumeral and ISymbol, plus
     *  IHexLiteral, which the Strings theory's (_ char H) uses, and IBinaryLiteral, which no theory uses
     *  but which is parsed so that a solver reports it; each theory decides which kinds it accepts. */
    static public interface IIndex extends IExpr {
    }

    /** This interface represents non-negative integers of arbitrary size. */
    static public interface INumeral extends ILiteral, IIndex, ISexpr.IToken<BigInteger> {
        //@ ensures compareTo(BigInteger.ZERO) >= 0;
        /*@ pure */
        /** The numeral's value. */
        BigInteger value();

        /** The value as an int, or Integer.MAX_VALUE if it is larger (never wrapped) */
        //@ ensures value().compareTo(BigInteger.valueOf(Integer.MAX_VALUE)) <= 0 ==> value().intValue() == \result;
        //@ ensures value().compareTo(BigInteger.valueOf(Integer.MAX_VALUE)) > 0 ==> \result == Integer.MAX_VALUE;
        //@ ensures \result >= 0;
        /*@ pure */
        int intValue();

    }

    /** This interface represents non-negative decimal numbers of arbitrary size
     * (i.e. an arbitrary non-negative integer divided by an arbitrary non-negative power of ten).
     */
    static public interface IDecimal extends ILiteral, ISexpr.IToken<BigDecimal> {
        //@ pure
        /** The decimal's value. */
        BigDecimal value();
    }

    /** This interface represents SMT-LIB symbols; symbols that are the same name (e.g. {@code |a|} and
     *  {@code a}) have equal value() (see {@link Content#same(ISymbol, ISymbol)}).
     */
    static public interface ISymbol extends IAttributeValue, IIdentifier, IIndex, ISexpr.IToken<String> {
        /** A String giving the canonical value of symbol. */
        //@ pure
        String value();

        /** A printable String giving the original text of this symbol. */
        //@ pure
        @Override
        String toString();
    }

    /** Pairs a sort name with its arity; used in declare-datatype and declare-datatypes. */
    static public interface ISortDeclaration extends INode, IPosable {
        /** The sort name. */
        ISymbol symbol();
        /** The number of sort parameters. */
        INumeral arity();
    }

    /** A selector declaration within a constructor; pairs a selector name with its result sort. */
    static public interface ISelector extends INode, IPosable {
        /** The selector name. */
        ISymbol symbol();
        /** The sort of the selected field. */
        ISort sort();
        //@ pure
        @Override
        String toString();
    }

    /** A constructor declaration within a datatype; pairs a constructor name with its selectors. */
    static public interface IConstructor extends INode, IPosable {
        /** The constructor name. */
        ISymbol symbol();
        /** The constructor's selectors, in order. */
        List<? extends ISelector> selectors();
        //@ pure
        @Override
        String toString();
    }

    /** This interface represents SMT-LIB attribute and infoflag names. */
    static public interface IKeyword extends ISexpr.IToken<String> {
        /** A canonical representation of keyword key */
        //@ pure
        String value();

        /** The original textual representation of the keyword */
        //@ pure
        @Override
        String toString();

        /** Helpful method that indicates the class of expression, used in human-readable messages. */
        //@ pure
        String kind();
    }

    /** This interface represents SMT-LIB binary literals */
    static public interface IBinaryLiteral extends ILiteral, IIndex, ISexpr.IToken<String> {
        /** Returns a canonical value of the binary literal: 0 and 1 digits from MSB to LSB */
        String value();

        /** The binary value as an unsigned integer */
        BigInteger intValue();

        /** Number of binary bits */
        int length();
    }

    /** This interface represents SMT-LIB hex literals */
    static public interface IHexLiteral extends ILiteral, IIndex, ISexpr.IToken<String> {
        /** Returns the hex digits as written, from most-significant to least-significant */
        String value(); 

        /** The hex value as an unsigned integer */
        BigInteger intValue();

        /** Number of hex digits */
        int length();
    }

    /** This interface represents SMT-LIB string literals */
    static public interface IStringLiteral extends ILiteral, ISexpr.IToken<String> {
        /** Returns the value without enclosing quotes and without any escape sequences; there may be explicit new line (and other white space characters) */
        //@ pure
        String value();

        /** Returns a value with enclosing quotes and appropriate SMT-LIB escape sequences so that the String value
         * can be represented with SMT-LIB printable characters; the result may have explicit newline characters. */
        //@ pure
        @Override
        String toString();
    }

    /** This interface represents SMT-LIB expressions that are a function identifier applied to one or more arguments. */
    static public interface IFcnExpr extends IExpr {
        /** The function identifier */
        //@ pure
        IQualifiedIdentifier head();

        /** The arguments of the function */
        //@ ensures \result.size() > 0;
        //@ pure
        List<IExpr> args();
    }

    /** This interface represents SMT-LIB identifiers for function ids (either ids or parameterized ids
     * or as-type identifiers) */
    static public interface IQualifiedIdentifier extends IExpr {
        /** The head symbol of the identifier */
        ISymbol headSymbol();
    }

    /** This interface represents SMT-LIB identifiers (either ids or parameterized ids) */
    static public interface IIdentifier extends IQualifiedIdentifier {
        /** The head symbol of the identifier */
        @Override
        ISymbol headSymbol();

        /** The identifier that declares what this one names, as type checking found it (#226, #230): for
         *  a function or constant, the symbol of its declaring command, a binder's variable, a function
         *  parameter, or a theory's declaration (for the bit-vector and floating-point operators, which
         *  the theories state only in prose, a shared identifier with no position); for a sort name, the
         *  declaring identifier of the sort (for an indexed sort such as (_ BitVec 8), likewise a shared
         *  identifier with no position); for a constructor in a match pattern, the constructor's.
         *  For a use of a sort parameter, the parameter's symbol, set when the use is parsed (#231).
         *  Null if none was recorded (e.g. not yet checked). A sort name's link is not cleared on pop,
         *  unlike an expression's. */
        /*@Nullable*/ IIdentifier declaration();

        /** Records the identifier that declares what this one names (see {@link #declaration()}) */
        void setDeclaration(/*@Nullable*/ IIdentifier declaration);
    }

    /** This interface represents SMT-LIB identifiers that are sort qualifiers on function ids */
    static public interface IAsIdentifier extends IQualifiedIdentifier {
        /** The head of the identifier */
        IIdentifier head();

        /** The head symbol of the identifier */
        @Override
        ISymbol headSymbol();

        /** The Sort qualifier */
        ISort qualifier();
    }

    /** This interface represents SMT-LIB parameterized identifiers */
    static public interface IParameterizedIdentifier extends IIdentifier {

        /** The head symbol of the identifier */
        ISymbol head();

        /** All indices of the identifier: INumeral or ISymbol, or the literals IIndex describes.
         *  Symbol indices are allowed only in SMT-LIB V2.5 and later. */
        //@ ensures \result.size() > 0;
        List<IIndex> indices();
    }

    /** This interface represents an SMT-LIB expression with attributes. */
    static public interface IAttributedExpr extends IExpr {
        //@ pure
        /** The expression being annotated. */
        IExpr expr();

        //@ ensures \result.size() > 0;
        //@ pure
        /** The attributes, in order. */
        List<IAttribute<?>> attributes();
    }

    /** This interface represents the value of a {@code :pattern} attribute: a list of terms
     *  (a multi-pattern), written in the concrete syntax as {@code ( t1 ... tn )}. SMT-LIB 2.7
     *  (Section 3.6.5) allows the list to be empty. */
    static public interface IPatternTerms extends IAttributeValue, INode {
        //@ pure
        /** The terms of the multi-pattern, in order. */
        List<IExpr> terms();
    }

    /** This interface represents an SMT-LIB attribute-value pair; the value may be null (keyword-only attribute). */
    static public interface IAttribute<TT extends IAttributeValue> extends INode, IPosable, IResponse {
        //@ pure
        /** The attribute's keyword. */
        IKeyword keyword();

        //@ pure
        /** The attribute's value, or null if it has none. */
        /*@Nullable*/ TT attrValue();
    }

    /** This interface represents a declaration of a parameter and its sort */
    static public interface IDeclaration extends INode, IPosable {
        /** The declared variable. */
        ISymbol parameter();
        /** The variable's sort. */
        ISort sort();
    }

    /** A function declaration: a name, a parameter list (sorted variables), and a result sort;
     *  used in the header list of define-funs-rec. */
    static public interface IFunctionDeclaration extends INode, IPosable {
        /** The function name. */
        ISymbol symbol();
        /** The function's parameters, in order. */
        List<IDeclaration> parameters();
        /** The function's result sort. */
        ISort sort();
    }

    /** This interface represents a binding of a parameter and an expression */
    static public interface IBinding extends INode, IPosable {
        /** The bound variable. */
        ISymbol parameter();
        /** The expression bound to the variable. */
        IExpr expr();
    }

    /** This interface represents an SMT-LIB let-expression */
    static public interface ILet extends IExpr {
        //@ ensures \result.size() > 0;
        /** The bindings, in order. */
        List<IBinding> bindings();
        /** The body, in which the bindings are in scope. */
        IExpr expr();
    }

    /** This interface represents an SMT-LIB quantified forall expression */
    static public interface IForall extends IExpr {
        //@ ensures \result.size() > 0;
        /** The bound variables. */
        List<IDeclaration> parameters();
        /** The body of the quantifier. */
        IExpr expr();
    }

    /** This interface represents an SMT-LIB quantified exists expression */
    static public interface IExists extends IExpr {
        //@ ensures \result.size() > 0;
        /** The bound variables. */
        List<IDeclaration> parameters();
        /** The body of the quantifier. */
        IExpr expr();
    }

    /** This interface represents an SMT-LIB lambda expression: {@code (lambda (sorted_var+) term)}.
     *  Lambda is only available as of SMT-LIB version 2.7 and later ("2.7ff") -- it was added to
     *  the {@code <term>} grammar as part of the optional {@code HO-Core} theory (see
     *  {@code SMT/logics/HO-Core.smt2}), the same way the non-standard {@code par}-polymorphic
     *  {@code declare-fun} extension documents its own version/scope restrictions elsewhere.
     *  jSMTLIB has no general runtime mechanism that would reject this node under an older
     *  configured version merely for existing; {@link org.smtlib.TypeChecker#visit(ILambda)}
     *  does check the configured SMT-LIB version explicitly, the same way it already does for
     *  {@link IMatch}. A lambda's own sort is the function/array sort mapping its parameters'
     *  sorts to its body's sort -- see {@code TypeChecker.visit(ILambda)} for exactly how (and
     *  under what conditions) that result sort is computed, using the SMT-LIB 2.7 {@code
     *  (-> sort+ sort)} function-sort constructor that HO-Core also declares. */
    static public interface ILambda extends IExpr {
        //@ ensures \result.size() > 0;
        /** The lambda's parameters. */
        List<IDeclaration> parameters();
        /** The body of the lambda. */
        IExpr expr();
    }

    /** This interface represents an error, e.g. a parsing error that is part of a larger
     * expression.  Using an error expression as a sub-expression allows further error
     * checking to be performed. It is an error to type-check, print or execute one (#116).
     */
    static public interface IError extends IExpr {
        /** Returns an informational message about the error */
        String value();
    }

    /** This interface represents a match pattern: either a bare symbol (variable/nullary-constructor)
     *  or a constructor applied to zero or more variable symbols. */
    static public interface IPattern extends INode, IPosable {
        /** The constructor, or the variable for a bare-symbol pattern. */
        ISymbol constructor();
        /** The variables bound to the constructor's fields; empty for a bare symbol. */
        List<ISymbol> params();

        /** True if written in parentheses; (c), with no variables, is not SMT-LIB but is parsed (with an
         *  error) so that type checking reports it as well */
        default boolean parenthesized() { return !params().isEmpty(); }
    }

    /** This interface represents one case in a match expression: a pattern and its body. */
    static public interface IMatchCase extends INode, IPosable {
        /** The case's pattern. */
        IPattern pattern();
        /** The case's body, evaluated when the pattern matches. */
        IExpr body();
    }

    /** This interface represents an SMT-LIB 2.7 match expression. */
    static public interface IMatch extends IExpr {
        /** The expression being matched. */
        IExpr expr();
        /** The cases, in order. */
        List<IMatchCase> cases();
    }

}
