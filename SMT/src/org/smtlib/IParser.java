/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.io.IOException;
import java.io.Writer;
import java.util.List;

import org.smtlib.IExpr.IBinding;
import org.smtlib.IExpr.IDeclaration;
import org.smtlib.IExpr.IIdentifier;
import org.smtlib.IExpr.IQualifiedIdentifier;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.sexpr.Parser;

/** This is the interface to a parser for SMT-LIB.  The interface is independent
 * of the concrete syntax being used; a specific implementation of this interface
 * will implement a specific concrete syntax for the SMT-LIB abstract syntax.
 *
 * <p>Errors are handled in one of two ways, as in an SMT-LIB solver, which answers an error and goes on:
 * <ul>
 * <li>The <b>entry points</b> -- {@link #parseCommand()}, {@link #parseScript()}, {@link #parseExpr()},
 * {@link #parseKeyword()}, {@link #parseAttributeValue()}, {@link #parseLogic()}, {@link #parseTheory()} and
 * {@link #parseResponse(String)} -- never throw a ParserException. A parse error is reported once, through
 * the configuration's log, and recorded as {@link #lastError()}; the method then returns null (an error
 * command, for parseCommand, and an error response, for parseResponse).</li>
 * <li>The other parse methods, and the lexical methods of ILexer, are <b>building blocks</b>, used by the
 * parser itself and by a command's parse method (see the User Guide on adding a command). They throw a
 * ParserException, which the entry point that called them reports.</li>
 * </ul>
 * An IOException, a failure to read the input, is not a parse error: every method passes it on.
 */
public interface IParser extends ILexer {

    /** Returns the configuration with which the parser was instantiated. */
    SMT.Configuration smt();

    /** Returns the most recent error, or null */
    IResponse.IError lastError();

    /** Returns true if the command most recently returned by parseCommand() had a syntax error
     *  that parsing recovered from; such a command is not sent to a solver */
    boolean commandHasError();

    /** Parses an attribute (keyword with optional value); a building block, which throws a ParserException
     * if an error occurs */
    /*@Nullable*/IExpr.IAttribute<?> parseAttribute() throws IOException, ParserException;

    /** Parses a value for an attribute; an entry point, which reports an error and returns null */
    /*@Nullable*/IAttributeValue parseAttributeValue() throws IOException;

    /** Parses the next SMT-LIB command. Input that is not a valid command is reported and returned as
     * an ICommand.Ierror, which reprints the input but cannot be executed or
     * canonically printed; a command that follows that input is returned by the next call.
     * @return the command, an ErrorCommand, or null at the end of input
     * @throws java.io.IOException if an IO problem happened during parsing
     */
    /*@Nullable*/ ICommand parseCommand() throws IOException;

    /** Parses an SMT-LIB command script.  The result is either a string literal or a 
     * parenthesized list of commands (which are parenthesized themselves); the string literal
     * denotes the name of a file from which the commands are read when the command is executed;
     * if the script is included directly, it is parsed, but typechecking is performed in
     * context upon execution.
     * If any errors occur, messages are logged
     * and null is returned, with the parser advancing through a matching right parenthesis.
     * @return the parsed script
     * @throws java.io.IOException if an IO error occurs in reading input
     */
    /*@Nullable*/ ICommand.IScript parseScript() throws IOException;

    /** Parses a term or formula; an entry point, which reports an error and returns null if there is no
     *  term or formula */
    /*@Nullable*/ IExpr parseExpr()  throws IOException;

    /** Converts the text of a solver's reply into a response; text that is not SMT-LIB becomes an error
     *  response. The solver adapters read every reply with the parser of the configured factory
     *  ({@code smtConfig.smtFactory}), so a factory's parser must read SMT-LIB responses whatever concrete
     *  syntax it reads for commands. */
    IResponse parseResponse(String response) throws IOException;

    /** Parses an SMT-LIB symbol; throws a ParserException if there is no symbol */
    /*@Nullable*/ IExpr.ISymbol parseSymbol()  throws IOException, ParserException;

    /** Parses an SMT-LIB literal of any kind; throws a ParserException if there is no literal */
    /*@Nullable*/ IExpr.ILiteral parseLiteral()  throws IOException, ParserException;

    /** Parses an SMT-LIB numeral; throws a ParserException if there is no numeral */
    /*@Nullable*/ IExpr.INumeral parseNumeral()  throws IOException, ParserException;

    /** Parses an SMT-LIB decimal literal; throws a ParserException if there is no decimal literal */
    /*@Nullable*/ IExpr.IDecimal parseDecimal()  throws IOException, ParserException;

    /** Parses an SMT-LIB binary literal; throws a ParserException if there is no binary literal */
    /*@Nullable*/ IExpr.IBinaryLiteral parseBinary()  throws IOException, ParserException;

    /** Parses an SMT-LIB hex literal; throws a ParserException if there is no hex literal */
    /*@Nullable*/ IExpr.IHexLiteral parseHex()  throws IOException, ParserException;

    /** Parses an SMT-LIB string literal; throws a ParserException if there is no valid string literal */
    /*@Nullable*/ IExpr.IStringLiteral parseStringLiteral()  throws IOException, ParserException;

    /** Parses an SMT-LIB keyword; an entry point, which reports an error and returns null if there is no
     *  valid keyword (the token is then not consumed) */
    /*@Nullable*/ IExpr.IKeyword parseKeyword()  throws IOException;

    /** Parses a qualified identifier (either a symbol, a parameterized identifier, or an as identifier)
     * from the token stream, throwing a ParserException if there is not one.
     */
    /*@Nullable*/ IQualifiedIdentifier parseQualifiedIdentifier() throws IOException, ParserException;

    /** Parses an identifier (either a symbol or a parameterized identifier)
     * from the token stream, throwing a ParserException if there is not one.
     */
    /*@Nullable*/ IIdentifier parseIdentifier() throws IOException, ParserException;

    /** Parses a sort, throwing a ParserException if a valid sort is not in the 
     * next parser tokens.
     */
    /*@Nullable*/ ISort parseSort(List<ISort.IParameter> parameters) throws IOException, ParserException;

    /** Parses an SMT-LIB logic definition; an entry point, which reports an error and returns null if there is
     *  no valid logic definition */
    /*@Nullable*/ ILogic parseLogic() throws IOException;

    /** Parses an SMT-LIB theory definition; an entry point, which reports an error and returns null if there is
     *  no valid theory definition */
    /*@Nullable*/ ITheory parseTheory() throws IOException;

    /** Parses a binding "(id expression)", throwing a ParserException if an error occurs */
    /*@Nullable*/ IBinding parseBinding() throws IOException, ParserException;

    /** Parses a datatype declaration */
    /*@Nullable*/ ISort.IDatatype parseDatatype() throws IOException, ParserException;

    /** Parses a selector declaration "(symbol sort)" */
    /*@Nullable*/ IExpr.ISelector parseSelector() throws IOException, ParserException;

    /** Parses a constructor declaration "(symbol selector*)" */
    /*@Nullable*/ IExpr.IConstructor parseConstructor() throws IOException, ParserException;

    /** Parses a function declaration "(symbol (sorted_var*) sort)" used in define-funs-rec */
    /*@Nullable*/ IExpr.IFunctionDeclaration parseFunctionDeclaration() throws IOException, ParserException;

    /** Parses a declaration "(id sort)", throwing a ParserException if an error occurs */
    /*@Nullable*/ IDeclaration parseDeclaration() throws IOException, ParserException;

    /** Parses a parenthesized sequence of let-bindings, throwing a ParserException if an error occurs */
    /*@Nullable*/ List<IBinding> parseBindings() throws IOException, ParserException;

    /** Parses a parenthesized sequence of IDeclaration items, throwing a ParserException if an error occurs */
    /*@Nullable*/ List<IDeclaration> parseDeclarations() throws IOException, ParserException;

    /** The interface for the parser/printer factory */
    public static interface IFactory {
        /** Creates a parser that reads and parses concrete syntax from the given source */
        IParser createParser(SMT.Configuration smtConfig, ISource source);

        /** Creates a character source from the given CharSequence; the second argument is just to be
         * used as a location designator.
         */
        ISource createSource(CharSequence cs, /*@Nullable*/String filepath);

        /** Creates a character source from the given file */
        ISource createSource(SMT.Configuration smtConfig, java.io.File file) throws java.io.FileNotFoundException;

        /** Creates a character source from the given stream */
        ISource createSource(SMT.Configuration smtConfig, java.io.InputStream file, Object location);

        /** Creates a printer */
        IPrinter createPrinter(SMT.Configuration smtConfig, Writer w);
    }

    /** An exception thrown if parsing is to be aborted. */
    public static class ParserException extends Exception {
        private static final long serialVersionUID = 1L;

        /** The location of the parsing problem */
        @SuppressWarnings("serial")
        protected /*@Nullable*//*@ReadOnly*/ IPos pos;

        /** Creates a parse exception from the given problem location and error message */
        public ParserException(/*@Nullable*//*@ReadOnly*/IPos pos, String msg) { 
            super(msg); 
            this.pos = pos;
        }

        /** Returns the error position */
        public /*@Nullable*//*@ReadOnly*/ IPos pos() { return this.pos; }
    }

    /** An exception to be thrown if there is an unrecoverable problem scanning the syntax */
    public static class SyntaxException extends ParserException {
        private static final long serialVersionUID = 1L;

        /** Creates an exception from the given problem location and error message */
        public SyntaxException(/*@Nullable*//*@ReadOnly*/IPos pos, String msg) { super(pos, msg); }
    }

    /** An exception to be thrown if parsing is to be intentionally aborted (and restarted, ignoring
     * any tokens since the last successful call to the parser). Nothing throws it at present: whether to
     * delete it or provide an abort mechanism is #268. */
    public static class AbortInputException extends RuntimeException {
        private static final long serialVersionUID = 1L;

        /** Signals that interactive input was intentionally aborted by the user. */
        public AbortInputException() { super(); }
    }

    /** Functional interface for a lambda that parses one element from a Parser. */
    @FunctionalInterface
    public interface ElementParser<T> {
        /** Parses and returns one element. */
        T parse() throws IOException, ParserException;
    }

    /** Parses a parenthesized list of terms from the given parser. */
    public default List<IExpr> parseListTerms(Parser p) throws IOException, ParserException {
        return p.parseList(p::expr, "term", false);
    }

}
