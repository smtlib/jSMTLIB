/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.impl;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.util.*;

import org.smtlib.*;
import org.smtlib.IExpr.IConstructor;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.IVisitor.VisitorException;

/** This class defines a number of subclasses that implement the SMT-LIB abstract AST;
 * they are used by commands and expressions. */
public abstract class SMTExpr implements IExpr {

    /** Constructor for subclasses */
    protected SMTExpr() {}

    /** The first character of s that no SMT-LIB version allows in a string literal, or if inSymbol in a
     *  symbol (also | and \\), or -1 if there is none: a control character other than tab, line feed and
     *  carriage return, or DEL */
    static int illegalChar(String s, boolean inSymbol) {
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if ((c < ' ' && c != '\t' && c != '\n' && c != '\r') || c == 127) return c;
            if (inSymbol && (c == '|' || c == '\\')) return c;
        }
        return -1;
    }

    /** Returns list, which may not be null or contain null and which the grammar requires to be
     *  non-empty; throws IllegalArgumentException with msg if it is empty (#174) */
    static <T> List<T> nonEmpty(List<T> list, String msg) {
        if (Require.elements(list, "the list").isEmpty()) throw new IllegalArgumentException(msg);
        return list;
    }

    /** Abstract base class for all literal value AST nodes; holds the typed value and provides a shared implementation. */
    static abstract public class Literal<T> extends Pos.AbstractExpr {
        /** The literal's value. */
        protected T value;

        /** Creates a literal with the given value. */
        public Literal(T value) { this.value = Require.nonNull(value, "a literal's value"); }

        /** The literal's value. */
        public T value() { return value; }

        public boolean isError() { return false; }
    }

    /** This class represents an SMT Numeral expression or syntax token */
    static public class Numeral extends Literal<BigInteger> implements INumeral {
        /** The value, or Integer.MAX_VALUE if it is larger */
        protected int number;

        /** Constructs a Numeral with the given value, which must not be negative (#174) */
        public Numeral(BigInteger i) {
            super(nonNegative(i));
            number = value.bitLength() > 31 ? Integer.MAX_VALUE : value.intValue();
        }

        /** Constructs a Numeral with the given value, which must not be negative (#174) */
        public Numeral(int i) {
            super(nonNegative(BigInteger.valueOf(i)));
            number = i;
        }

        private static BigInteger nonNegative(BigInteger i) {
            if (i.signum() < 0) throw new IllegalArgumentException("A numeral may not be negative: " + i);
            return i;
        }

        @Override
        public int intValue() { return number; }

        @Override
        public String kind() { return "numeral"; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** This class represents an SMT String literal expression or syntax token */
    static public class StringLiteral extends Literal<String> implements IStringLiteral {

        // The 'value' field holds an unquoted string

        /** Creates a string literal.  If {@code quoted} is true the argument is the raw SMT-LIB text
         * (with enclosing quotes and escape sequences), unescaped per the given Configuration's
         * rules (escaping is version-dependent -- see {@code Utils.unescape}); if false it is
         * already the unescaped Java string and {@code smtConfig} is unused. Issue #22: this used
         * to read a single static {@code SMTExpr.smtConfig} field shared process-wide, so which
         * Configuration's rules applied depended on whichever Configuration was most recently
         * constructed anywhere in the process, not the one actually driving this literal's
         * construction.
         */
        public StringLiteral(SMT.Configuration smtConfig, String value, boolean quoted) {
            this(smtConfig, value, quoted, true);
        }

        /** As above; if check, throws IllegalArgumentException for a character no SMT-LIB version allows
         *  in a string literal (#174). The lexer, which reports such a character itself, does not check. */
        protected StringLiteral(SMT.Configuration smtConfig, String value, boolean quoted, boolean check) {
            super(quoted ? smtConfig.utils.unescape(value) : value);
            int c = check ? illegalChar(this.value, false) : -1;
            if (c >= 0) throw new IllegalArgumentException("A string literal may not contain the character with code " + c);
        }

        @Override
        public String kind() { return "string-literal"; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** This class represents an SMT Decimal literal expression or syntax token */
    static public class Decimal extends Literal<BigDecimal> implements IDecimal {

        /** Creates a Decimal literal with the given value, which must not be negative (#174) */
        public Decimal(BigDecimal v) {
            super(v);
            if (v.signum() < 0) throw new IllegalArgumentException("A decimal may not be negative: " + v.toPlainString());
        }

        @Override
        public String kind() { return "decimal"; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** This class represents an SMT Keyword syntax token */
    static public class Keyword extends Pos.Printable implements IKeyword {
        /** The keyword's text, including the leading colon. */
        protected String value;

        /** Creates a Keyword from the given canonical string (including the leading colon); throws
         *  IllegalArgumentException if it is not a colon followed by a simple symbol's characters, not
         *  starting with a digit (#174). Whether it is a reserved word depends on the version. */
        public Keyword(String v) {
            this(v, true);
        }

        /** As above, checking only if check: the lexer reports an illegal keyword itself (#185) */
        protected Keyword(String v, boolean check) {
            super();
            value = v.intern();
            if (check && !isSimpleKeyword(v)) throw new IllegalArgumentException("Not a legal SMT-LIB keyword: \"" + v + "\"");
        }

        /** Whether v is a colon followed by letters, digits and the characters {@code ~!@$%^&*_-+=<>.?/}, the first not a digit */
        public static boolean isSimpleKeyword(String v) {
            if (v.length() < 2 || v.charAt(0) != ':' || Character.isDigit(v.charAt(1))) return false;
            for (int i = 1; i < v.length(); i++) {
                char c = v.charAt(i);
                if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
                        || "~!@$%^&*_-+=<>.?/".indexOf(c) >= 0)) return false;
            }
            return true;
        }

        @Override
        public String value() { return value; }

        @Override
        public String kind() { return "keyword"; }

        @Override
        public boolean isOK() { return false; }

        @Override
        public boolean isError() { return false; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** This class represents an SMT as-identifier AST */
    static public class AsIdentifier extends Pos.AbstractExpr implements IAsIdentifier {
        /** The identifier being qualified. */
        protected IIdentifier head;
        /** The sort given by the {@code as}. */
        protected ISort qualifier;

        /** Creates an as-identifier from the given base identifier and sort qualifier. */
        public AsIdentifier(IIdentifier symbol, ISort qualifier) {
            this.head = Require.nonNull(symbol, "the identifier");
            this.qualifier = Require.nonNull(qualifier, "the sort");
        }

        @Override
        public IIdentifier head() { return head; }

        @Override
        public ISymbol headSymbol() { return head.headSymbol(); }

        @Override
        public ISort qualifier() { return qualifier; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** This class represents an SMT parameterized-identifier AST (e.g. {@code (_ BitVec 32)}). */
    static public class ParameterizedIdentifier extends Pos.AbstractExpr implements IParameterizedIdentifier {

        /** The identifier that declares what this one names (#226) */
        protected /*@Nullable*/ IIdentifier declaration;
        @Override public /*@Nullable*/ IIdentifier declaration() { return declaration; }
        @Override public void setDeclaration(/*@Nullable*/ IIdentifier declaration) { this.declaration = declaration; }
        /** The identifier's head symbol. */
        protected ISymbol head;
        /** The indices, in order. */
        protected List<IIndex> indices;

        /** Creates a parameterized identifier from the given head symbol and index list. */
        public ParameterizedIdentifier(ISymbol symbol, List<IIndex> indices) {
            this.head = Require.nonNull(symbol, "the symbol");
            this.indices = nonEmpty(indices, "An indexed identifier must have at least one index");
        }

        @Override
        public ISymbol head() { return head; }

        @Override
        public ISymbol headSymbol() { return head; }

        @Override
        public List<IIndex> indices() { return indices; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** This class represents an SMT Symbol */
    static public class Symbol extends Pos.AbstractExpr implements ISymbol {

        /** The identifier that declares what this one names (#226) */
        protected /*@Nullable*/ IIdentifier declaration;
        @Override public /*@Nullable*/ IIdentifier declaration() { return declaration; }
        @Override public void setDeclaration(/*@Nullable*/ IIdentifier declaration) { this.declaration = declaration; }

        /** The canonical text: without enclosing bars. */
        protected String value;
        /** The text as written, with any enclosing bars. */
        protected String originalString;

        /** The argument is a Symbol string, with or without enclosing bars; throws IllegalArgumentException
         *  if the value contains a character no SMT-LIB version allows in a symbol: | (so also a lone or
         *  unmatched bar), \\ or a control character (#174). Reserved words and characters beyond ASCII
         *  depend on the version, so the type checker reports them. */
        public Symbol(String v) {
            this(v, true);
        }

        /** As above, checking only if check: the lexer reports an illegal symbol itself */
        protected Symbol(String v, boolean check) {
            value = isBarQuoted(v) ? v.substring(1,v.length()-1) : v;
            originalString = v;
            int c = check ? illegalChar(value, true) : -1;
            if (c == '|' || c == '\\') throw new IllegalArgumentException("A symbol may not contain the character " + (char)c + ": " + v);
            if (c >= 0) throw new IllegalArgumentException("A symbol may not contain the character with code " + c);
        }

        /** Whether v is enclosed in a pair of bars */
        public static boolean isBarQuoted(String v) {
            return v.length() >= 2 && v.charAt(0) == '|' && v.charAt(v.length()-1) == '|';
        }

        /** Returns the unique string for this symbol (e.g. modulo enclosing bars) */
        @Override
        public String value() { return value; }

        @Override
        public ISymbol headSymbol() { return this; }

        @Override
        public String kind() { return "symbol"; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }

        /** Returns the original String - use for debugging and use a printer to print to concrete syntax. */
        @Override
        public String toString() { return originalString; }

        @Override
        public boolean isOK() { return isSuccess() || isEmpty(); }

        @Override
        public boolean isSuccess() { return value.equals(Response.OK); }

        @Override
        public boolean isEmpty() { return value.isEmpty(); }

        @Override public boolean isError() { return false; }
    }

    /** Represents a function-application expression: a qualified identifier applied to a list of argument expressions. */
    static public class FcnExpr extends Pos.AbstractExpr implements IFcnExpr {
        /** The function being applied. */
        protected IQualifiedIdentifier id;
        /** The arguments, in order. */
        protected List<IExpr> args;

        /** Creates a function application from the given identifier and argument list. */
        public FcnExpr(IQualifiedIdentifier id, List<IExpr> args) {
            this.id = Require.nonNull(id, "the function");
            this.args = nonEmpty(args, "A function application must have at least one argument");
        }

        @Override
        public IQualifiedIdentifier head() { return id; }

        @Override
        public List<IExpr> args() { return args; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** Represents an SMT-LIB binary literal (e.g. {@code #b1010}); the value string contains only {@code 0} and {@code 1} digits. */
    static public class BinaryLiteral extends Literal<String> implements IBinaryLiteral {
        /** The number of binary digits. */
        protected int length;
        /** The value as an unsigned integer. */
        protected BigInteger intValue;

        /** Creates a binary literal from a string of {@code 0} and {@code 1} digits (no {@code #b} prefix). */
        public BinaryLiteral(String unquotedValue) {
            super(unquotedValue);
            if (!unquotedValue.matches("[01]+")) {
                throw new IllegalArgumentException("Not the digits of a binary literal: " + unquotedValue);
            }
            length = unquotedValue.length();
            intValue = new BigInteger(unquotedValue,2);
        }

        @Override
        public BigInteger intValue() { return intValue; }

        @Override
        public int length() { return length; }

        @Override
        public String kind() { return "binary"; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents an SMT-LIB hex literal (e.g. {@code #xDEAD}); the value string holds the hex digits as written. */
    static public class HexLiteral extends Literal<String> implements IHexLiteral {
        /** The number of hexadecimal digits. */
        protected int length;
        /** The value as an unsigned integer. */
        protected BigInteger intValue;

        /** Creates a hex literal from a string of hex digits (no {@code #x} prefix). */
        public HexLiteral(String unquotedValue) {
            super(unquotedValue);
            if (!unquotedValue.matches("[0-9a-fA-F]+")) {
                throw new IllegalArgumentException("Not the digits of a hexadecimal literal: " + unquotedValue);
            }
            length = unquotedValue.length();
            intValue = new BigInteger(unquotedValue,16);
        }

        @Override
        public BigInteger intValue() { return intValue; }

        @Override
        public int length() { return length; }

        @Override
        public String kind() { return "hex-literal"; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents an SMT-LIB let expression: a list of bindings and a body expression. */
    static public class Let extends Pos.AbstractExpr implements ILet {
        /** The bindings, in order. */
        protected List<IBinding> bindings;
        /** The body. */
        protected IExpr expression;

        /** Creates a let expression with the given bindings and body. */
        public Let(List<IBinding> bindings, IExpr expr) {
            this.bindings = nonEmpty(bindings, "At least one variable must be bound by let");
            this.expression = Require.nonNull(expr, "the body");
        }

        @Override
        public List<IBinding> bindings() { return bindings; }

        @Override
        public IExpr expr() { return expression; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** Represents an SMT-LIB existential quantifier expression. */
    static public class Exists extends Pos.AbstractExpr implements IExists {
        /** The bound variables. */
        protected List<IDeclaration> parameters;
        /** The body. */
        protected IExpr expression;

        /** Creates an exists expression with the given bound variable declarations and body. */
        public Exists(List<IDeclaration> parameters, IExpr expr) {
            this.parameters = nonEmpty(parameters, "At least one variable must be bound by exists");
            this.expression = Require.nonNull(expr, "the body");
        }

        @Override
        public List<IDeclaration> parameters() { return parameters; }

        @Override
        public IExpr expr() { return expression; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** Represents an SMT-LIB universal quantifier expression. */
    static public class Forall extends Pos.AbstractExpr implements IForall {
        /** The bound variables. */
        protected List<IDeclaration> parameters;
        /** The body. */
        protected IExpr expression;

        /** Creates a forall expression with the given bound variable declarations and body. */
        public Forall(List<IDeclaration> parameters, IExpr expr) {
            this.parameters = nonEmpty(parameters, "At least one variable must be bound by forall");
            this.expression = Require.nonNull(expr, "the body");
        }

        @Override
        public List<IDeclaration> parameters() { return parameters; }

        @Override
        public IExpr expr() { return expression; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** Represents an SMT-LIB lambda expression (SMT-LIB 2.7ff, HO-Core theory). */
    static public class Lambda extends Pos.AbstractExpr implements ILambda {
        /** The parameters. */
        protected List<IDeclaration> parameters;
        /** The body. */
        protected IExpr expression;

        /** Creates a lambda expression with the given bound variable declarations and body. */
        public Lambda(List<IDeclaration> parameters, IExpr expr) {
            this.parameters = nonEmpty(parameters, "At least one variable must be bound by lambda");
            this.expression = Require.nonNull(expr, "the body");
        }

        @Override
        public List<IDeclaration> parameters() { return parameters; }

        @Override
        public IExpr expr() { return expression; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** Represents a sort declaration (symbol and arity) used in declare-datatype and declare-datatypes. */
    static public class SortDeclaration extends Pos.Printable implements IExpr.ISortDeclaration {
        /** The sort name. */
        protected ISymbol symbol;
        /** The number of sort parameters. */
        protected INumeral arity;

        /** Creates a sort declaration for the given sort name and arity. */
        public SortDeclaration(ISymbol symbol, INumeral arity) {
            this.symbol = Require.nonNull(symbol, "the sort symbol");
            this.arity = Require.nonNull(arity, "the arity");
        }

        @Override public ISymbol symbol() { return symbol; }
        @Override public INumeral arity() { return arity; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents a selector declaration within a datatype constructor. */
    static public class Selector extends Pos.Printable implements ISelector {
        /** The selector name. */
        protected ISymbol symbol;
        /** The sort of the selected field. */
        protected ISort sort;

        /** Creates a selector with the given name and result sort. */
        public Selector(ISymbol symbol, ISort sort) {
            this.symbol = Require.nonNull(symbol, "the selector");
            this.sort = Require.nonNull(sort, "the sort");
        }

        @Override public ISymbol symbol() { return symbol; }

        @Override public ISort sort() { return sort; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents a constructor declaration within a datatype, consisting of a name and a list of selectors. */
    static public class Constructor extends Pos.Printable implements IConstructor {
        //@ nullable
        /** The constructor name. */
        protected ISymbol symbol;
        /** The selectors, in order. */
        protected List<ISelector> selectors;

        /** Creates a constructor with the given name and list of selector declarations. */
        public Constructor(ISymbol symbol, List<ISelector> selectors) {
            this.symbol = Require.nonNull(symbol, "the constructor");
            this.selectors = Require.elements(selectors, "the selectors");
        }

        @Override public ISymbol symbol() { return symbol; }

        @Override public List<ISelector> selectors() { return selectors; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents a datatype body: a list of constructors and (for parametric forms) a list of sort parameter symbols. */
    static public class Datatype extends Pos.Printable implements ISort.IDatatype {
        /** The constructors. */
        protected List<IConstructor> constructors;
        /** The sort parameters of a parametric datatype, or null. */
        /*@ nullable */ protected List<ISymbol> symbols;

        /** Creates a datatype body; {@code symbols} is non-null only for parametric (par) forms. */
        public Datatype(List<IConstructor> constructors, /*@ nullable */ List<ISymbol> symbols) {
            this.constructors = nonEmpty(constructors, "A datatype must have at least one constructor");
            this.symbols = symbols == null ? null : nonEmpty(symbols, "A par list must have at least one sort parameter");
        }

        @Override public List<IConstructor> constructors() { return constructors; }

        @Override public /*@ nullable */ List<ISymbol> symbols() { return symbols; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents a sorted variable declaration (parameter name and its sort), used in forall/exists/define-fun. */
    static public class Declaration extends Pos.Printable implements IDeclaration {
        /** The variable. */
        protected ISymbol parameter;
        /** The variable's sort. */
        protected ISort sort;

        /** Creates a declaration binding the given symbol to the given sort. */
        public Declaration(ISymbol parameter, ISort sort) {
            this.parameter = Require.nonNull(parameter, "the variable");
            this.sort = Require.nonNull(sort, "the sort");
        }

        @Override
        public ISymbol parameter() { return parameter; }

        @Override
        public ISort sort() { return sort; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents a function declaration header (name, sorted parameters, result sort), used in define-funs-rec. */
    static public class FunctionDeclaration extends Pos.Printable implements IExpr.IFunctionDeclaration {
        /** The function name. */
        protected ISymbol symbol;
        /** The parameters, in order. */
        protected List<IDeclaration> parameters;
        /** The result sort. */
        protected ISort sort;

        /** Creates a function declaration with the given name, parameter declarations, and result sort. */
        public FunctionDeclaration(ISymbol symbol, List<IDeclaration> parameters, ISort sort) {
            this.symbol = Require.nonNull(symbol, "the function");
            this.parameters = Require.elements(parameters, "the parameters");
            this.sort = Require.nonNull(sort, "the sort");
        }

        @Override public ISymbol symbol() { return symbol; }

        @Override public List<IDeclaration> parameters() { return parameters; }

        @Override public ISort sort() { return sort; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents a let-binding: a symbol bound to an expression. */
    static public class Binding extends Pos.Printable implements IBinding {
        /** The bound variable. */
        protected ISymbol parameter;
        /** The expression bound to it. */
        protected IExpr expression;

        /** Creates a binding of the given symbol to the given expression. */
        public Binding(ISymbol parameter, IExpr expr) {
            this.parameter = Require.nonNull(parameter, "the variable");
            this.expression = Require.nonNull(expr, "the bound term");
        }

        @Override
        public ISymbol parameter() { return parameter; }

        @Override
        public IExpr expr() { return expression; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents an SMT-LIB attribute: a keyword optionally paired with a value. */
    static public class Attribute<TT extends IAttributeValue> extends Pos.Printable implements IAttribute<TT> {
        /** The attribute's keyword. */
        protected IKeyword keyword;
        /** The attribute's value, or null if it has none. */
        protected TT value;

        /** Creates an attribute from the given keyword and (possibly null) value. */
        public Attribute(IKeyword keyword, /*@Nullable*/ TT value) {
            this.keyword = Require.nonNull(keyword, "the keyword");
            this.value = value;
        }

        @Override
        public IKeyword keyword() { return keyword; }

        @Override
        public TT attrValue() { return value; }

        @Override public boolean isOK() { return false; }
        @Override public boolean isError() { return false; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents the value of a {@code :pattern} attribute: a list of trigger terms. */
    static public class PatternTerms extends Pos.Printable implements IExpr.IPatternTerms {
        /** The terms, in order. */
        protected List<IExpr> terms;

        /** Creates a pattern from the given (possibly empty) list of terms. */
        public PatternTerms(List<IExpr> terms) {
            this.terms = Require.elements(terms, "the pattern terms");
        }

        @Override
        public List<IExpr> terms() { return terms; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents an SMT-LIB attributed expression ({@code (! expr attrs...)}). */
    static public class AttributedExpr extends Pos.AbstractExpr implements IAttributedExpr {
        /** The expression being annotated. */
        protected IExpr expression;
        /** The attributes, in order. */
        protected List<IAttribute<?>> attributes;

        /** Creates an attributed expression from the given base expression and attribute list. */
        public AttributedExpr(IExpr expression, List<IAttribute<?>> attributes) {
            this.expression = Require.nonNull(expression, "the annotated term");
            this.attributes = nonEmpty(attributes, "An annotated term must have at least one attribute");
        }

        @Override
        public IExpr expr() { return expression; }

        @Override
        public List<IAttribute<?>> attributes() { return attributes; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** A logic definition, as read from a logic file. */
    static public class Logic extends Pos.Printable implements ILogic {
        /** The configuration this logic instance is scoped to; see issue #22. */
        protected final SMT.Configuration smtConfig;

        /** The name of the logic */
        protected ISymbol logicName;

        /** The logic's attributes — last occurrence wins for duplicate keywords */
        protected Map<String,IAttribute<?>> attributes = new HashMap<String,IAttribute<?>>();

        /** All logic attributes in source order, preserving duplicates */
        protected List<IAttribute<?>> attributesList = new ArrayList<>();

        /** Creates a logic */
        public Logic(SMT.Configuration smtConfig, ISymbol name, Collection<IAttribute<?>> attributes) {
            this.smtConfig = smtConfig;
            this.logicName = Require.nonNull(name, "the logic name");
            this.attributesList.addAll(Require.elements(attributes, "the attributes"));
            for (IAttribute<?> attr: attributes) {
                this.attributes.put(attr.keyword().value(),attr);
            }
        }

        /** The name of the logic */
        @Override
        public ISymbol logicName() { return logicName; }

        /** The attributes, as a Map, keyed by the value of the attribute's keyword */
        @Override
        public Map<String,IAttribute<?>> attributes() { return attributes; }

        @Override
        public List<IAttribute<?>> attributeList() { return attributesList; }

        /** The value of a given attribute */
        @Override
        public /*@Nullable*/IAttributeValue value(IKeyword keyword) {
            IAttribute<?> attr = attributes.get(keyword.value());
            if (attr == null) return null;
            return attr.attrValue();
        }

        @Override
        public void validExpression(IExpr expr)  throws IVisitor.VisitorException {}

        @Override
        public void checkFcnDeclaration(IExpr.IIdentifier id, List<ISort> argSorts, ISort resultSort, /*@Nullable*/IExpr definition) throws IVisitor.VisitorException {}

        @Override
        public void checkSortDeclaration(IIdentifier id, List<ISort.IParameter> params, ISort expr) throws IVisitor.VisitorException {}

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** A theory definition, as read from a theory file. */
    static public class Theory extends Pos.Printable implements ITheory {
        /** The name of the theory */
        protected ISymbol theoryName;

        /** The theory attributes — last occurrence wins for duplicate keywords */
        protected Map<String,IAttribute<?>> attributes = new HashMap<String,IAttribute<?>>();

        /** All theory attributes in source order, preserving duplicates */
        protected List<IAttribute<?>> attributesList = new ArrayList<>();

        /** Creates a theory */
        public Theory(ISymbol name, Collection<IAttribute<?>> attributes) {
            this.theoryName = Require.nonNull(name, "the theory name");
            this.attributesList.addAll(Require.elements(attributes, "the attributes"));
            for (IAttribute<?> attr: attributes) {
                this.attributes.put(attr.keyword().value(),attr);
            }
        }

        /** The name of the theory */
        @Override
        public ISymbol theoryName() { return theoryName; }

        /** The attributes, as a Map, keyed by the value of the attribute's keyword */
        @Override
        public Map<String,IAttribute<?>> attributes() { return attributes; }

        @Override
        public List<IAttribute<?>> attributeList() { return attributesList; }

        /** The value of a given attribute (last occurrence wins for duplicate keywords) */
        @Override
        public /*@Nullable*/ IAttributeValue value(IKeyword keyword) {
            IAttribute<?> attr = attributes.get(keyword.value());
            if (attr == null) return null;
            return attr.attrValue();
        }

        /** All values for a given attribute keyword, in source order */
        @Override
        public List<IAttributeValue> values(IKeyword keyword) {
            List<IAttributeValue> result = new ArrayList<>();
            for (IAttribute<?> attr : attributesList) {
                if (Content.same(attr.keyword(), keyword)) {
                    result.add(attr.attrValue());
                }
            }
            return result;
        }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents an expression-level error node inserted during parsing to allow error recovery. */
    static public class Error extends Pos.AbstractExpr implements IError {
        /** The error message. */
        protected String message;

        /** Creates an error expression node with the given informational message. */
        public Error(String msg) {
            message = Require.nonNull(msg, "the message");
        }

        /** Returns the error message */
        @Override
        public String value() { return this.message; }

        @Override
        public boolean isError() { return true; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }

    /** Represents a match pattern: a constructor name applied to zero or more variable symbols. */
    static public class Pattern extends Pos.Printable implements IExpr.IPattern {
        /** The constructor, or the variable for a bare-symbol pattern. */
        protected ISymbol constructor;
        /** The variables bound to the constructor's fields. */
        protected List<ISymbol> params;

        /** Whether the pattern was written as (c), in parentheses with no variables */
        protected boolean emptyParentheses = false;

        /** Creates a pattern from the given constructor symbol and variable list. */
        public Pattern(ISymbol constructor, List<ISymbol> params) {
            this.constructor = Require.nonNull(constructor, "the constructor");
            this.params = Require.elements(params, "the pattern variables");
        }

        /** Creates a pattern that is written in parentheses even if it has no variables, as (c) */
        public Pattern(ISymbol constructor, List<ISymbol> params, boolean parenthesized) {
            this(constructor, params);
            this.emptyParentheses = parenthesized && params.isEmpty();
        }

        @Override public ISymbol constructor() { return constructor; }
        @Override public List<ISymbol> params() { return params; }
        @Override public boolean parenthesized() { return emptyParentheses || !params.isEmpty(); }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents a single case in a match expression: a pattern and its result body. */
    static public class MatchCase extends Pos.Printable implements IExpr.IMatchCase {
        /** The pattern. */
        protected IExpr.IPattern pattern;
        /** The body. */
        protected IExpr body;

        /** Creates a match case from the given pattern and body expression. */
        public MatchCase(IExpr.IPattern pattern, IExpr body) {
            this.pattern = Require.nonNull(pattern, "the pattern");
            this.body = Require.nonNull(body, "the body");
        }

        @Override public IExpr.IPattern pattern() { return pattern; }
        @Override public IExpr body() { return body; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** Represents an SMT-LIB 2.7 match expression: an expression matched against a list of cases. */
    static public class Match extends Pos.AbstractExpr implements IExpr.IMatch {
        /** The expression being matched. */
        protected IExpr expression;
        /** The cases, in order. */
        protected List<IExpr.IMatchCase> cases;

        /** Creates a match expression from the given scrutinee and list of cases. */
        public Match(IExpr expr, List<IExpr.IMatchCase> cases) {
            this.expression = Require.nonNull(expr, "the matched term");
            this.cases = nonEmpty(cases, "A match expression must have at least one case");
        }

        @Override public IExpr expr() { return expression; }
        @Override public List<IExpr.IMatchCase> cases() { return cases; }

        @Override
        public <T> T accept(org.smtlib.IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }

    }
}
