/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.sexpr;

import java.io.IOException;

import java.lang.reflect.Constructor;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.util.*;

import org.smtlib.*;
import org.smtlib.ICommand.IScript;
import org.smtlib.IExpr.*;
import org.smtlib.impl.*;
import org.smtlib.impl.SMTExpr.Keyword;
import org.smtlib.impl.SMTExpr.StringLiteral;
import org.smtlib.impl.SMTExpr.Symbol;

/** Parses the standard SMT-LIB concrete syntax to produce ASTs of objects that
 * are instances of the org.smtlib.* interfaces.
 */
public class Parser extends Lexer implements IParser {
    /** A handle to the parent SMTConfig object, in order to see command-line options
     * etc. that are fields of smtConfig */
    final private SMT.Configuration smtConfig;

    /** Returns a handle to the parent SMTConfig object, in order to see command-line options
     * etc. that are fields of smtConfig */
    public SMT.Configuration smt() { return smtConfig; }

    /** The most recent error, or null */
    public /*@ Nullable */ IResponse.IError lastError = null;

    public /*@ Nullable */ IResponse.IError lastError() { return lastError; }

    /** Whether the command being parsed (or last returned) had a recoverable syntax error */
    protected boolean commandHasError = false;

    @Override
    public boolean commandHasError() { return commandHasError; }

    /** The (common) factory used to generate objects */
    final protected IExpr.IFactory factory;

    /** Returns an IPos object for the given character start and end 
     * positions and including a reference to the parser's source object. 
     * @param start the start character position (counting from 0)
     * @param end the end character position (one past the last actual character to be included)
     * @return the IPos object representing the character range within the parser's current source
     */
    public /*@Nullable*//*@ReadOnly*/ IPos pos(/*@Nullable*//*@ReadOnly*/IPos start, /*@Nullable*//*@ReadOnly*/IPos end) { 
        if (start == null || end == null) return null;
        return pos(start.charStart(),end.charEnd()); 
    }

    /** Returns an IPos object for the given character start and end 
     * positions and including a reference to the parser's source object. 
     * @param start the start character position (counting from 0)
     * @param end the end character position (one past the last actual character to be included)
     * @return the IPos object representing the character range within the parser's current source
     */
    public /*@Nullable*/ IPos pos(int start, int end) { 
        return new Pos(start,end,source()); 
    }

    /** Creates a Parser using an SMT configuration object and a source for
     * characters; ordinarily use a factory to obtain a parser.
     */
    public Parser(SMT.Configuration smtConfig, ISource src) {
        super(smtConfig, src);
        this.smtConfig = smtConfig;
        this.factory = smtConfig.exprFactory;
    }


    // See the documentation in the interface
    @Override
    public /*@Nullable*/ICommand.IScript parseScript() throws IOException {
        // A script's commands are not interactive input: interactive is false while they are parsed
        boolean interactive = smtConfig.interactive;
        IScript scr;
        try {
            StringLiteral filename;
            if (!isLP()) {
                filename = parseStringLiteral();
                    scr = (Script) smtConfig.commandFactory.script(filename, null);
            } else {
                // This loop skips over invalid commands, producing error messages (parseCommand
                // returns null); the resulting script is valid, but misses the invalid entries
                smtConfig.interactive = false;
                ICommand s;
                List<ICommand> res = new LinkedList<ICommand>();
                int scriptDepth = depth;
                parseLP();
                // A single command where a script belongs, e.g. (exec (check-sat)): the script's '('
                // was the command's, so its first token is the command's name
                if (peekToken() instanceof IExpr.ISymbol name) {
                    report(error(name.pos(), "A script is a parenthesized list of commands; this looks like one command: enclose it in another pair of parentheses"));
                    skipToDepth(scriptDepth);
                    return null;
                }
                boolean anyError = false;
                while (!isRP()) {
                    // Without this, a script lacking its closing parenthesis (e.g. one written
                    // without the enclosing ( ... ), whose first command's '(' was taken as the
                    // script's) loops forever at the end of input: parseCommand() returns null
                    // there without consuming anything.
                    if (isEOD()) {
                        throw new ParserException(pos(currentPos()-1, currentPos()),
                                "Unexpected end of input: the script is missing its closing parenthesis");
                    }
                    s = parseCommand();
                    if (s instanceof ErrorCommand || s == null) anyError = true;
                    else res.add(s);
                }
                parseRP();
                if (anyError) return null;
                scr = (Script) smtConfig.commandFactory.script(null, res);
            }
            if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Completed input");
        } catch (ParserException e) {
            report(e);
            return null;
        } finally {
            smtConfig.interactive = interactive;
        }
        return scr;
    }

    /** This field is used to communicate the beginning LP while parsing commands */
    public /*@Nullable*/ ILexToken savedlp;

    /** Whether the caller discards the rest of the line after an error (with --abort on interactive
     *  standard input, SMT.doParser calls abortLine), so the parser does not skip ahead itself:
     *  that could consume, or wait for, lines typed after the error */
    private boolean recoverByLine() {
        return smtConfig.abort && smtConfig.interactive;
    }

    /** This field is used only to communicate the position of the name of a command to the command creator
     * (instead of using method arguments).
     */
    public /*@ReadOnly*/ ISymbol commandName;

    /** Parses the next text in the source as a SMT-LIB command; if an error occurs, the error is logged
     *  and the method skips through a matching number of right parentheses.
     *  @return the parsed command; a C_comment for a comment on its own line; an ErrorCommand holding
     *  input that did not parse; or null at the end of input
     */
    //@ nullable
    /*@Nullable*/
    /*@Mutable*/
    public Command parseCommand() throws IOException {
        commandHasError = false;
        Command comment = parseComment();
        if (comment != null) return comment;
        Command command = parseOne();
        ErrorCommand e = errorCommand;
        errorCommand = null;
        return e != null ? e : command;
    }

    /** At the top level (not within another command), if a comment comes next (after white space),
     *  returns it as a C_comment, whose leading trivia is that white space and whose trailing trivia is
     *  its line break; else null. It is read without looking past its line. A comment after a command on
     *  the same line is that command's trailing trivia. */
    private /*@Nullable*/ Command parseComment() throws IOException {
        if (sourceEntries != null) return null;
        int[] c = scanCommentLine();
        if (c == null) return null;
        int start = c[0], i = c[1], e = c[2];
        CharSequence cs = source().chars();
        // its text, forwarded to a solver, keeps the line's indentation
        int line = i;
        while (line > start && cs.charAt(line - 1) != '\n' && cs.charAt(line - 1) != '\r') line--;
        org.smtlib.command.C_comment comment = new org.smtlib.command.C_comment(cs.subSequence(line, e).toString());
        comment.setPos(new Lexer.TokenPos(start, i, e, source()));
        comment.setTrailingEnd(c[3]);
        return comment;
    }

    /** Parses the next command, or returns null if there is none; the input consumed that is not in
     *  the command is left in errorCommand */
    private /*@Nullable*/ Command parseOne() throws IOException {
        boolean savedTopLevel = smtConfig.topLevel;
        Command command = null;
        errorCommand = null;
        // A command parsed within another (exec) records its own entries, then becomes one of the outer's
        List<Object> outerEntries = sourceEntries;
        ILexToken outerLp = savedlp;
        ISymbol outerName = commandName;
        int outerStartDepth = commandStartDepth;
        boolean outerInCommand = inCommand;
        sourceEntries = new java.util.ArrayList<>();
        savedlp = null; // until this command's '(' is read
        claimNodes = smtConfig.sourceTokens;
        try {
            commandStartDepth = depth;
            inCommand = true;
            try {
                ILexToken rp = null;
                if (isEOD()) return null;
                try {
                    savedlp = parseLP();
                } catch (ParserException e) {
                    // Stray token at command level (e.g. a bare identifier, or a comment
                    // missing its leading ';' so its words are lexed as bare tokens instead);
                    // an earlier bad command was skipped through its end, so this is a fresh
                    // problem, not a leftover of that one. A fresh problem previously wasn't
                    // reported at all unless --verbose was on, which in interactive mode
                    // looked like the parser was just hanging (it was actually blocking on
                    // getToken(), below, waiting for a '(' that was never coming), and in a
                    // file could silently discard everything after the stray token if no
                    // further '(' ever appeared.
                    // peekToken() re-examines the same token parseLP() just failed on
                    // (parseLP() never consumes on failure), so this is safe to call here.
                    ParserException reported = error(
                            peekToken(),
                            "Expected a command (beginning with '(') or a comment (beginning with ';') here, not a #");
                    if (reported.getMessage() != null) smtConfig.log.logError(smtConfig.responseFactory.error(reported.pos(), reported.getMessage()));
                    if (recoverByLine()) {
                        // consumed, so it is the ErrorCommand; the caller discards the rest of the line
                        getToken();
                        return null;
                    }
                    // Skip to the next LP, matching old null-return behavior -- but log
                    // how many tokens were skipped, for debuggability.
                    // Within a list of commands (a script), stop also before the ')' that ends the
                    // list: it belongs to the enclosing command
                    int skipped = 0;
                    do { if (isEOD()) return null; getToken(); ++skipped; }
                    while (!(isLP() && depth <= commandStartDepth)
                            && !(isRP() && commandStartDepth > 0 && depth == commandStartDepth));
                    if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Skipped " + skipped + " stray token(s) while recovering to the next command");
                    return null;
                }
                smtConfig.topLevel = false;
                Symbol sym = parseSymbolOrReservedWord("Expected a symbol here, not a #");
                if (sym == null) {
                    if (!recoverByLine()) skipToDepth(commandStartDepth);
                    return null;
                }
                commandName = sym;
                String name = sym.value();
                try {
                    // To create a command, we invoke the 'parse' method (that has a Parser argument)
                    // in the class corresponding to the given command name.
                    // The parse method is supposed to consume its argument from the parser source;
                    // the method does not parse the final right-parenthesis or check that there is no
                    // extraneous material beyond the last argument parsed - those checks are done here
                    // for all commands. We also set the IPos value for the command here.
                    // If an error occurs in parsing the command, an error message should be logged and
                    // null returned (if null is returned, an error message is expected to have been logged).

                    // This call translates a name to the class that implements the command with that name.
                    // The user can change the lookup behavior by assigning a new command finder object in
                    // the configuration
                    Class<? extends ICommand> clazz = smt().commandFinder.findCommand(name);
                    if (clazz == null) {
                        lastError = smtConfig.log.logError(smtConfig.responseFactory.error(sym.pos(), "Unknown command: " + name));
                        command = null;
                    } else {
                        // Call the static parser method of the command class; that will create an
                        // instance of the appropriate command, initialized according to the parsed data.
                        // If the parse fails, null is returned and an error will have been logged.
                        Method m = clazz.getMethod("parse",Parser.class);
                        command = (Command)m.invoke(null,this);
                        rp = null;
                        if (command != null) {
                            if (!isRP()) {
                                lastError = smtConfig.log.logError(atCommandBoundary()
                                        ? smtConfig.responseFactory.error(savedlp.pos(), NOT_CLOSED)
                                        : smtConfig.responseFactory.error(peekToken().pos(),
                                        "Too many arguments or extraneous material after the command or missing right parenthesis"));
                            } else {
                                rp = parseRP();
                            }
                        }
                    }
                } catch (InvocationTargetException ex) {
                    Throwable target = ex.getTargetException();
                    if (target instanceof ParserException) {
                        throw (ParserException) target;
                    }
                    if (target instanceof IParser.AbortInputException) {
                        // nothing throws it at present (#268)
                        org.smtlib.Utils.jacocoNeverExecuted();
                        throw (IParser.AbortInputException) target;
                    }
                    if (target instanceof IOException) {
                        throw (IOException) target;
                    }
                    // Resource exhaustion is reported by its error alone; a stack trace is noise
                    if (target instanceof StackOverflowError) {
                        lastError = smtConfig.log.logError(smtConfig.responseFactory.error(sym.pos(), "Stack overflow occurred while parsing input"));
                        throw new ParserException(null,null);
                    } else if (target instanceof OutOfMemoryError) {
                        lastError = smtConfig.log.logError(smtConfig.responseFactory.error(sym.pos(), "Out of memory error occurred while parsing input"));
                        throw new ParserException(null,null);
                    } else {
                        ex.printStackTrace(smtConfig.log.getDiag());
                        lastError = smtConfig.log.logError(smtConfig.responseFactory.error(sym.pos(), target.toString()));
                        target.printStackTrace(smtConfig.log.getDiag());
                    }
                }
                if (command == null || rp == null) {
                    command = null;
                    if (!recoverByLine()) skipToDepth(commandStartDepth);
                }
                if (command != null) {
                    setPos(command,pos(savedlp.pos(),rp.pos()));
                }
            } catch (ParserException e) {
                if (atCommandBoundary()) {
                    lastError = smtConfig.log.logError(smtConfig.responseFactory.error(savedlp.pos(), NOT_CLOSED));
                } else if (e.getMessage() != null) {
                    lastError = smtConfig.log.logError(smtConfig.responseFactory.error(e.pos(),e.getMessage()));
                }
                if (!recoverByLine()) {
                    try { skipToDepth(commandStartDepth); } catch (ParserException ex) { /* already recovering */ }
                }
            }
        } catch (IOException e) {
            throw e; // a failed read, not a parse error
        } catch (Exception e) {
            // at this command's '(', if it was read
            IPos pos = savedlp == null ? null : savedlp.pos();
            lastError = smtConfig.responseFactory.error(pos,"Error while parsing command: " + e);
            e.printStackTrace(smtConfig.log.getDiag());
            smtConfig.log.logError(lastError);
        } finally {
            inCommand = outerInCommand;
            smtConfig.topLevel = savedTopLevel;
            errorCommand = errorCommand(sourceEntries, command);
            // The rest of the line is the trailing trivia of the last thing parsed at the top level (#92)
            Command last = command != null ? command : errorCommand;
            if (last != null && outerEntries == null) {
                try {
                    last.setTrailingEnd(scanTrailing());
                } catch (IOException e) {
                    // left without trailing trivia; the read fails again for the next token
                }
            }
            sourceEntries = outerEntries;
            if (outerEntries == null && atCommandBoundary()) {
                endAtCommandBoundary();
                depth = commandStartDepth;
            }
            commandStartDepth = outerStartDepth;
            if (outerEntries != null) {
                if (last != null) outerEntries.add(last);
                // the outer command's parse goes on
                savedlp = outerLp;
                commandName = outerName;
            }
        }
        return command;
    }

    /** The error for a command that a command boundary ended (#263) */
    static final String NOT_CLOSED = "This command is not closed before the next command begins";

    /** The depth at which the command being parsed began; after an error, the rest of the command is
     *  skipped back to it, through the command's closing parenthesis (#238) */
    private int commandStartDepth = 0;

    /** Whether parseCommand is parsing a command (not, e.g., a solver's response) */
    private boolean inCommand = false;

    /** With SMT.Configuration.recoverAtCommandStart, inside a command, a left parenthesis that begins a
     *  line (after spaces or tabs) and is followed by a command name starts another command (#263) */
    @Override
    protected boolean startsCommand(ILexToken lp) {
        if (!smtConfig.recoverAtCommandStart || !inCommand || depth <= commandStartDepth) return false;
        try {
            int start = lp.pos().charStart();
            int i = start - 1;
            while (i >= 0 && (csr.charAt(i) == ' ' || csr.charAt(i) == '\t')) i--;
            if (i >= 0 && csr.charAt(i) != '\n' && csr.charAt(i) != '\r') return false;
            int j = start + 1;
            while (j < csr.length() && (csr.charAt(j) == ' ' || csr.charAt(j) == '\t')) j++;
            int k = j;
            while (k < csr.length() && (Character.isLetterOrDigit(csr.charAt(k)) || "~!@$%^&*_-+=<>.?/".indexOf(csr.charAt(k)) >= 0)) k++;
            return k > j && smtConfig.commandFinder.findCommand(csr.subSequence(j, k).toString()) != null;
        } catch (CharSequenceInfinite.EndOfInputException e) {
            return false;
        }
    }

    /** The input the last parseOne consumed that is not in the command it returned, which precedes
     *  that command (all of the consumed input if it returned null): a command that failed to parse,
     *  or stray tokens; null if there is none (#92, #116) */
    private /*@Nullable*/ ErrorCommand errorCommand;

    /** An ErrorCommand holding the recorded entries before command (all of them if it is null), or null
     *  if there are none */
    private static /*@Nullable*/ ErrorCommand errorCommand(List<Object> entries, /*@Nullable*/ Command command) {
        int end = command == null || command.pos() == null ? Integer.MAX_VALUE : command.pos().charStart();
        List<Object> skipped = new ArrayList<>(entries.size());
        for (Object e : entries) if (position(e).charStart() < end) skipped.add(e);
        if (skipped.isEmpty()) return null;
        IPos first = position(skipped.get(0));
        IPos last = position(skipped.get(skipped.size() - 1));
        ErrorCommand c = new ErrorCommand(skipped);
        c.setPos(Pos.span(first, last));
        return c;
    }

    /** The position of a recorded token or node */
    private static IPos position(Object entry) {
        return entry instanceof ILexToken t ? t.pos() : ((IPos.IPosable)entry).pos();
    }

    /** A helper check, called by command-specific parse methods in which the commands have no arguments */
    //@ requires savedlp != null && commandName != null;
    public boolean checkNoArg() throws IOException {
        try {
            if (!isRP()) {
                if (isEOD()) {
                    smtConfig.log.logError(smtConfig.responseFactory.error(
                            pos(savedlp.pos(),savedlp.pos()),
                            "The input ends with an unmatched left parenthesis"));
                    return false;
                }
                smtConfig.log.logError(smtConfig.responseFactory.error(
                        peekToken().pos(),
                        "A " + commandName + " command takes no arguments")); 
                return false;
            } else {
                return true;
            }
        } catch (ParserException e) {
            smtConfig.log.logError(smt().responseFactory.error(
                    e.pos(),
                    "A failure occurred while parsing a command: " + e));
            return false;
        }

    }


    /** Parses an Sexpr
     * @return an Sexpr or null if no more input
     * @throws ParserException if a parsing problem occurred, such as an invalid token or mismatched parentheses
     *  (a building block: see IParser)
     */
    /*@Nullable*/
    public ISexpr parseSexpr() throws IOException, ParserException {
        if (isEOD()) return null;
        ILexToken t = getToken();
        if (t.isRP()) {
            throw new ParserException(t.pos(),"Unexpected right parenthesis");
        }
        if (t.isLP()) {
            boolean saved = smtConfig.topLevel;
            try {
                smtConfig.topLevel = false;
                return parseSeq(t);
            } finally {
                smtConfig.topLevel = saved;
            }
        } 
        if (t.isError()) throw new ParserException(t.errorPos(), lexMessage(t));
        if (!(t instanceof ISexpr)) {
            throw new ParserException(t.pos(),"Token is not an S-expression token: " + t.getClass());
        }
        return (ISexpr)t;
    }

    /** Thrown by {@link #parseSexprList()}: the error, plus the list of s-expressions completed before it */
    public static final class SexprListException extends ParserException {
        private static final long serialVersionUID = 1L;

        @SuppressWarnings("serial")
        private final ISexpr.ISeq partial;

        /** Creates the exception from the error and the list read so far */
        public SexprListException(ParserException cause, ISexpr.ISeq partial) {
            super(cause.pos(), cause.getMessage());
            initCause(cause);
            this.partial = partial;
        }

        /** The top-level s-expressions completed before the error */
        public ISexpr.ISeq partial() { return partial; }
    }

    /** Reads the rest of the input as s-expressions, without interpreting them (e.g. as commands).
     * @return a list of every top-level s-expression; empty if there is none
     * @throws SexprListException at the first lexical error or unbalanced parenthesis; reading stops there
     */
    // FIXME - recover and continue after an error (#265)
    public ISexpr.ISeq parseSexprList() throws IOException, SexprListException {
        Sexpr.Seq seq = new Sexpr.Seq(new java.util.ArrayList<>());
        try {
            ISexpr e;
            while ((e = parseSexpr()) != null) seq.sexprs().add(e);
        } catch (ParserException e) {
            throw new SexprListException(e, seq);
        }
        List<ISexpr> list = seq.sexprs();
        if (!list.isEmpty()) setPos(seq, pos(list.get(0).pos(), list.get(list.size() - 1).pos()));
        return seq;
    }

    /** Parses and adds Sexpr to a list until parseSexpr returns null (indicating
     * a RightParen has been seen or end of input or an error)
     * @return a SExpr.Seq containing the sequence of SExpr seen
     * @throws ParserException if the list is not closed or holds an invalid token
     */
    public Sexpr.Seq parseSeq(ILexToken lp) throws IOException, ParserException {
        // Iterative, with explicit stacks of open lists and their left parentheses, since
        // solver output such as a z3 proof can nest deeper than the Java stack allows
        java.util.ArrayDeque<Sexpr.Seq> open = new java.util.ArrayDeque<>();
        java.util.ArrayDeque<ILexToken> lps = new java.util.ArrayDeque<>();
        Sexpr.Seq seq = new Sexpr.Seq(); // deliberate direct construction -- see ISexpr's class comment

        while (true) {
            ILexToken token = getToken();
            if (token.isRP()) {
                setPos(seq, pos(lp.pos(),token.pos()));
                if (open.isEmpty()) return seq;
                Sexpr.Seq done = seq;
                seq = open.pop();
                lp = lps.pop();
                seq.sexprs().add(done);
            } else if (token.isEOD()) {
                throw new IParser.ParserException(pos(lp.pos(),lp.pos()),"Unbalanced parentheses at end of input");
            } else if (token.isLP()) {
                open.push(seq);
                lps.push(lp);
                seq = new Sexpr.Seq();
                lp = token;
            } else if (token.isError()) {
                throw new ParserException(token.errorPos(), lexMessage(token));
            } else if (token instanceof ISexpr) {
                seq.sexprs().add((ISexpr)token);
            } else {
                // Every token the lexer makes is one of the above
                throw new ParserException(token.pos(), "INTERNAL ERROR: unexpected token " + token);
            }
        }
    }

    /** Parses a qualified identifier (either a symbol, a parameterized identifier, or an as identifier)
     * from the token stream, returning null (with logged error messages) if there is not one.
     */
    @Override
    public /*@Nullable*/IQualifiedIdentifier parseQualifiedIdentifier() throws IOException, ParserException {
        if (!isLP()) {
            return parseSymbol();
        } else {
            ILexToken lp = parseLP(); // will succeed since isLP() was true
            ISymbol head = parseSymbolOrReservedWord("Expected a symbol here, not a #");
            if (head.value().equals(Utils.AS)) {
                return parseAsIdentifierRest(lp);
            } else if (head.value().equals(Utils.PARAM)) {
                return parseIdentifierRest(lp);
            } else {
                throw error(head.pos(), "Invalid beginning of an identifier: expected either 'as' or '_' here");
            }
        }
    }

//    private <T extends IPos.IPosable> T setPos(T p, IPos pos) { p.setPos(pos); return p; }

    /** Parses an 'as' identifier, presuming the left-paren and the 'as' are already parsed,
     * from the token stream, returning null (with logged error messages) if there is not one.
     */
    private /*@Nullable*/ IAsIdentifier parseAsIdentifierRest(ILexToken lp) throws IOException, ParserException {
        IIdentifier name = parseIdentifier();
        ISort sort = parseSort(null);
        ILexToken rp = parseRP();
        IPos pos = pos(lp.pos(),rp.pos());
        return setPos(smtConfig.exprFactory.id(name,sort),pos);
    }

    /** Parses an identifier (either symbol or parameterized identifier) from the token
     * stream, returning null with logged error messages if there is not one.
     */
    public /*@Nullable*/IIdentifier parseIdentifier() throws IOException, ParserException {
        if (!isLP()) {
            return parseSymbol();
        } else {
            ILexToken lp = parseLP();
            ISymbol head = parseSymbolOrReservedWord("Expected a symbol here, not a #");
            if (head.value().equals(Utils.PARAM)) {
                return parseIdentifierRest(lp);
            } else {
                throw error(head.pos(), "Invalid beginning of an identifier: expected a '_' here");
            }
        }
    }

    /** Parses a parameterized identifier from the token stream, presuming the left
     * parenthesis and the underscore character are already read, return null with 
     * logged error messages if there is not one.
     * @param lp the token for the left parenthesis that starts the identifier
     * @return the token or null
     * @throws ParserException if unrecoverable error occurs
     */
    private IIdentifier parseIdentifierRest(ILexToken lp) throws IOException, ParserException {
        ISymbol name = parseSymbol();
        List<IIndex> indices = new LinkedList<IIndex>();
        do {
            if (isEOD()) {
                throw new ParserException(pos(lp.pos().charStart(),currentPos()), "Unexpected end of data while parsing a parameterized identifier");
            }
            ILexToken peek = peekToken();
            if (peek instanceof Symbol) {
                indices.add(parseSymbol());
            } else if (peek instanceof IHexLiteral) {
                indices.add(parseHex());
            } else if (peek instanceof IBinaryLiteral) {
                indices.add(parseBinary());
            } else {
                indices.add(parseNumeral());
            }
        } while (!isRP());
        ILexToken rp = parseRP();
        IPos pos = pos(lp.pos(), rp.pos());
        return setPos(smtConfig.exprFactory.id(name, indices), pos);
    }

    // See the documentation in the interface
    @Override
    public /*@Nullable*/IExpr parseExpr() throws IOException {
        return reported(this::expr);
    }

    /** Parses an expression: the building-block form of {@link #parseExpr()}, which throws
     *  a ParserException, unreported, if the next tokens are not a valid expression */
    public IExpr expr() throws IOException, ParserException {
        // Here we suffer a bit for using a hand-written top-down parser.
        // An IExpr can be
        //        literal
        //        symbol
        //        ( _ symbol index+ )
        //        ( as identifier sort )
        //        ( ! ...
        //        ( forall ...
        //        ( exists ...
        //        ( lambda ...
        //        ( let ...
        //        ( symbol ...
        //        ( ( _ symbol ...
        //        ( ( as ...
        if (!isLP()) {
            ILexToken token = getToken();
            if (token instanceof SMTExpr.Error) throw new ParserException(token.errorPos(), lexMessage(token));
            if (token instanceof IExpr) return (IExpr)token; // only literal and symbol tokens are IExprs
            throw error(token.pos(), "Expected an expression here");
        }
        ILexToken lp = getToken();
        IQualifiedIdentifier head;
        if (!isLP()) {
            head = parseSymbolOrReservedWord("Expected an identifier or reserved word here, not a #");
        } else {
            head = parseQualifiedIdentifier();
        }
        // head is now guaranteed non-null (throws on error)
        if (head instanceof ISymbol) { // in particular we want reserved words here
            String s = ((ISymbol)head).value();
            if (Utils.FORALL.equals(s)) {
                List<IDeclaration> decls = parseDeclarations();
                IExpr expr = expr();
                ILexToken rp = parseRP();
                if (decls.isEmpty()) throw new ParserException(pos(lp.pos(), rp.pos()), "At least one variable must be bound by forall");
                return setPos(smtConfig.exprFactory.forall(decls, expr), pos(lp.pos(), rp.pos()));
            } else if (Utils.EXISTS.equals(s)) {
                List<IDeclaration> decls = parseDeclarations();
                IExpr expr = expr();
                ILexToken rp = parseRP();
                if (decls.isEmpty()) throw new ParserException(pos(lp.pos(), rp.pos()), "At least one variable must be bound by exists");
                return setPos(smtConfig.exprFactory.exists(decls, expr), pos(lp.pos(), rp.pos()));
            } else if (Utils.LAMBDA.equals(s)) {
                List<IDeclaration> decls = parseDeclarations();
                IExpr expr = expr();
                ILexToken rp = parseRP();
                if (decls.isEmpty()) throw new ParserException(pos(lp.pos(), rp.pos()), "At least one variable must be bound by lambda");
                return setPos(smtConfig.exprFactory.lambda(decls, expr), pos(lp.pos(), rp.pos()));
            } else if (Utils.LET.equals(s)) {
                List<IBinding> decls = parseBindings();
                IExpr expr = expr();
                ILexToken rp = parseRP();
                if (decls.isEmpty()) throw new ParserException(pos(lp.pos(), rp.pos()), "At least one variable must be bound by let");
                return setPos(smtConfig.exprFactory.let(decls, expr), pos(lp.pos(), rp.pos()));
            } else if (Utils.MATCH.equals(s)) {
                IExpr scrutinee = expr();
                List<IExpr.IMatchCase> cases = parseList(this::parseMatchCase, "match case", true);
                ILexToken rp = parseRP();
                if (cases.isEmpty()) throw new ParserException(pos(lp.pos(), rp.pos()), "A match expression must have at least one case");
                return setPos(smtConfig.exprFactory.match(scrutinee, cases), pos(lp.pos(), rp.pos()));
            } else if (Utils.AS.equals(s)) {
                return parseAsIdentifierRest(lp);
            } else if (Utils.PARAM.equals(s)) {
                return parseIdentifierRest(lp);
            } else if (Utils.ATTRIBUTE.equals(s)) {
                IExpr expr = expr();
                List<IAttribute<?>> list = parseTermAttributeSequence();
                ILexToken rp = parseRP();
                if (list.isEmpty()) {
                    throw new ParserException(pos(lp.pos(), rp.pos()), "An annotated term must have at least one attribute");
                }
                return setPos(smtConfig.exprFactory.attributedExpr(expr,list),pos(lp.pos(), rp.pos()));
            }
        }
        List<IExpr> list = new LinkedList<IExpr>();
        while (!isRP()) {
            if (isEOD()) {
                throw new ParserException(pos(lp.pos().charStart(),currentPos()), "Unexpected end of data while parsing a sequence of expressions");
            }
            list.add(expr());
        }
        ILexToken rp = parseRP();
        IPos pos = pos(lp.pos(), rp.pos());
        if (list.isEmpty()) {
            // (f) is not a term and not constructible (#174): reported, and an error node takes its
            // place, so that parsing goes on (e.g. to report an unclosed enclosing parenthesis)
            String msg = "A function application must have at least one argument";
            recoverableError(pos, msg);
            return setPos(smtConfig.exprFactory.error(msg), pos);
        }
        return setPos(smtConfig.exprFactory.fcn(head,list), pos);
    }

    /** Parses a parenthesized sequence of IDeclaration items */
    public List<IDeclaration> parseDeclarations() throws IOException, ParserException {
        return parseList(this::parseDeclaration, "declaration", true);
    }

    /** Parses a parenthesized sequence of let-bindings */
    public List<IBinding> parseBindings() throws IOException, ParserException {
        return parseList(this::parseBinding, "binding", true);
    }

    /** Parses a selector declaration "(symbol sort)" */
    @Override
    public IExpr.ISelector parseSelector() throws IOException, ParserException {
        ILexToken lp = parseLP();
        ISymbol symbol = parseSymbol();
        ISort sort = parseSort(null);
        ILexToken rp = parseRP();
        return setPos(smtConfig.exprFactory.selector(symbol, sort), pos(lp.pos(), rp.pos()));
    }

    /** Parses a constructor declaration "(symbol selector*)" */
    @Override
    public IExpr.IConstructor parseConstructor() throws IOException, ParserException {
        ILexToken lp = parseLP();
        ISymbol symbol = parseSymbol();
        List<IExpr.ISelector> selectors = new LinkedList<>();
        while (!isRP() && !isEOD()) {
            selectors.add(parseSelector());
        }
        ILexToken rp = parseRP();
        return setPos(smtConfig.exprFactory.constructor(symbol, selectors), pos(lp.pos(), rp.pos()));
    }

    /** Parses a datatype declaration: "( constructor+ )" or "( par ( symbol+ ) ( constructor+ ) )" */
    @Override
    public ISort.IDatatype parseDatatype() throws IOException, ParserException {
        ILexToken lp = parseLP();
        List<IExpr.IConstructor> constructors = new LinkedList<>();
        List<IExpr.ISymbol> typeParams = null;
        if (!isLP()) {
            ISymbol par = parseSymbolOrReservedWord("Expected 'par' or a constructor beginning with '(' here, not a #");
            if (!"par".equals(par.value()))
                throw new ParserException(par.pos(), "Expected 'par' keyword here");
            typeParams = parseList(this::parseSymbol, "type parameter", false);
            ILexToken lp2 = parseLP();
            while (!isRP() && !isEOD()) constructors.add(parseConstructor());
            ILexToken rp2 = parseRP();
            if (constructors.isEmpty()) throw new ParserException(pos(lp2.pos(), rp2.pos()), "A datatype must have at least one constructor");
        } else {
            while (!isRP() && !isEOD()) constructors.add(parseConstructor());
        }
        ILexToken rp = parseRP();
        return setPos(smtConfig.exprFactory.datatype(constructors, typeParams), pos(lp.pos(), rp.pos()));
    }

    /** Parses a function declaration "( symbol ( sorted_var* ) sort )" used in define-funs-rec */
    @Override
    public IExpr.IFunctionDeclaration parseFunctionDeclaration() throws IOException, ParserException {
        ILexToken lp = parseLP();
        ISymbol symbol = parseSymbol();
        List<IDeclaration> params = parseList(this::parseDeclaration, "declaration", true);
        ISort sort = parseSort(null);
        ILexToken rp = parseRP();
        return setPos(smtConfig.exprFactory.functionDeclaration(symbol, params, sort), pos(lp.pos(), rp.pos()));
    }




    /** Parses a declaration "(id sort)", returning null with error messages if an error occurs */
    @Override
    public IDeclaration parseDeclaration() throws IOException, ParserException {
        ILexToken lp = parseLP();
        ISymbol sym = parseSymbol();
        ISort sort = parseSort(null);
        ILexToken rp = parseRP();
        return setPos(smtConfig.exprFactory.declaration(sym,sort), pos(lp.pos(), rp.pos()));
    }

    /** Parses a binding "(id expression)", returning null with error messages if an error occurs */
    @Override
    public IBinding parseBinding() throws IOException, ParserException {
        ILexToken lp = parseLP();
        ISymbol sym = parseSymbol();
        IExpr expr = expr();
        ILexToken rp = parseRP();
        return setPos(smtConfig.exprFactory.binding(sym,expr), pos(lp.pos(), rp.pos()));
    }

    /** Parses a parenthesized list of elements using the given element parser.
     * @param elementParser  lambda that parses one element
     * @param kind  singular noun describing the element type (e.g. "term"), used in error messages
     * @param allowEmpty  if false, throws when the list is empty
     */
    public <T> List<T> parseList(IParser.ElementParser<T> elementParser, String kind, boolean allowEmpty) throws IOException, ParserException {
        ILexToken next = peekToken();
        if (!next.isLP()) throw new ParserException(next.pos(), "Expected a parenthesized list of " + kind + "s beginning here");
        ILexToken lp = parseLP();
        List<T> list = new LinkedList<T>();
        while (!isRP() && !isEOD()) {
            list.add(elementParser.parse());
        }
        ILexToken rp = parseRP();
        if (!allowEmpty && list.isEmpty()) throw new ParserException(pos(lp.pos().charStart(), rp.pos().charEnd()), "Expected a parenthesized list of at least one " + kind);
        return list;
    }

    /** Parses a symbol, returning null with messages and not advancing the parser if an error occurs */
    @Override
    public /*@Nullable*/Symbol parseSymbol() throws IOException, ParserException {
        return parseSymbol("Expected a symbol here, not a #");
    }

    /** Parses a symbol (but not a reserved word unless the configuration field 'relax' is true), 
     * returning null with messages if an error occurs; the parser is advanced only if an actual symbol is parsed.  The error message
     * is given by the argument; it may contain a '#' character that will be replaced by the
     * kind() of the token actually observed; if the argument is null, no error message is
     * emitted. */
    public /*@Nullable*/Symbol parseSymbol(/*@Nullable*/String msg) throws IOException, ParserException {
        ILexToken token = peekToken();
        if (token instanceof Symbol) {
            ISymbol sym = (ISymbol)token;
            if (smtConfig.isReservedWord(sym.value())) {
                throw error(token.pos(),"A reserved word may not be used as a symbol here: " + token.toString());
            }
            token = getToken();
            return (Symbol)token;
        }
        if (token instanceof SMTExpr.Error) throw new ParserException(token.errorPos(), lexMessage(token));
        if (msg != null) throw error(token, msg);
        throw new ParserException(token.pos(), null);
    }

    /** Parses a symbol or a reserved word, returning null with messages if an error occurs.  The error message
     * is given by the argument; it may contain a '#' character that will be replaced by the
     * kind() of the token actually observed. */
    public /*@Nullable*/Symbol parseSymbolOrReservedWord(String msg) throws IOException, ParserException {
        ILexToken token = getToken();
        if (token instanceof Symbol) return (Symbol)token;
        throw error(token, msg);
    }

    /** Parses a literal, returning null with error messages if an error occurs. */
    @Override
    public /*@Nullable*/ILiteral parseLiteral() throws IOException, ParserException {
        ILexToken token = getToken();
        if (token instanceof ILiteral) return (ILiteral)token;
        throw error(token, "Expected a literal here, instead of a #");
    }

    /** Parses a numeral, returning null with error messages if an error occurs; if
     * the next token is not a numeral, the token is not consumed, */
    @Override
    public /*@Nullable*/INumeral parseNumeral() throws IOException, ParserException {
        ILexToken token = getToken(INumeral.class);
        if (token instanceof INumeral) return (INumeral)token;
        throw error(token, "Expected a numeral here, instead of a #");
    }

    /** Parses a decimal, returning null with the given message if an error occurs; if
     * the next token is not a decimal, the token is not consumed, */
    @Override
    public IDecimal parseDecimal() throws IOException, ParserException {
        ILexToken token = getToken(IDecimal.class);
        if (token instanceof IDecimal) return (IDecimal)token;
        throw error(token, "Expected a decimal here, instead of a #");
    }

    /** Parses a binary literal, returning null with the given message if an error occurs; if
     * the next token is not a binary literal, the token is not consumed, */
    @Override
    public IBinaryLiteral parseBinary() throws IOException, ParserException {
        ILexToken token = getToken(IBinaryLiteral.class);
        if (token instanceof IBinaryLiteral) return (IBinaryLiteral)token;
        throw error(token, "Expected a binary literal here, instead of a #");
    }

    /** Parses a hex literal, returning null with the given message if an error occurs; if
     * the next token is not a hex literal, the token is not consumed, */
    @Override
    public IHexLiteral parseHex() throws IOException, ParserException {
        ILexToken token = getToken(IHexLiteral.class);
        if (token instanceof IHexLiteral) return (IHexLiteral)token;
        throw error(token, "Expected a hex literal here, instead of a #");
    }

    /** Parses a string literal; throws a ParserException if the next token is not one */
    @Override
    public StringLiteral parseStringLiteral() throws IOException, ParserException {
        ILexToken token = getToken(IStringLiteral.class);
        if (token instanceof StringLiteral) return (StringLiteral)token;
        throw error(token, "Expected a string literal here, instead of a #");
    }

    // See the documentation in the interface
    @Override
    public /*@Nullable*/Keyword parseKeyword() throws IOException {
        return reported(this::keyword);
    }

    /** Parses a keyword: the building-block form of {@link #parseKeyword()}, which throws a
     *  ParserException, unreported, if the next token is not a keyword (the token is then not consumed) */
    public Keyword keyword() throws IOException, ParserException {
        ILexToken token = getToken(Keyword.class);
        if (token instanceof Keyword) return (Keyword)token;
        throw error(token, "Expected a keyword (beginning with a colon) here, instead of a #");
    }

    /** Parses a sort, returning null with error messages if a valid sort is not in the 
     * next parser tokens.
     */
    // Can be:
    //        id
    //        ( id sort+ )
    // so 
    //        symbol
    //        ( _ symbol numeral+ )
    //        ( symbol sort+ )
    //        ( ( _ symbol numeral+ ) sort+ )
    @Override
    public /*@Nullable*/Sort parseSort(List<ISort.IParameter> parameters) throws IOException, ParserException {
        if (!isLP()) {
            Symbol sym = parseSymbol();
            if (parameters != null) {
                for (ISort.IParameter p: parameters) {
                    // a use of the parameter: its own node, with the use's position (#231)
                    if (Content.same(p.identifier(), sym)) {
                        return p instanceof Sort.Parameter d ? new Sort.ParameterUse(d, sym) : (Sort)p;
                    }
                }
            }
            return setPos(new Sort.Application(sym),sym.pos());
        } else {
            ILexToken lp = parseLP();

            if (!isLP()) {
                ISymbol head = parseSymbolOrReservedWord("Expected a symbol or _ here, not a #");
                if (false) { // no longer reachable
                } else if (head.value().equals(Utils.PARAM)) {
                    IIdentifier id = parseIdentifierRest(lp);
                    return setPos(new Sort.Application(id),id.pos());
                }
                // else some other symbol

                List<ISort> list = parseSortList(parameters);
                ILexToken rp = parseRP();
                return parenthesizedSort(head, list, pos(lp.pos(),rp.pos()));
            } else {
                IIdentifier id = parseIdentifier();
                List<ISort> list = parseSortList(parameters);
                ILexToken rp = parseRP();
                return parenthesizedSort(id, list, pos(lp.pos(),rp.pos()));
            }
        }
    }

    /** A sort ( id sort+ ); (S), with no sorts, is reported, then kept so that type checking reports it too */
    private Sort parenthesizedSort(IIdentifier id, List<ISort> list, IPos pos) {
        if (list.isEmpty()) recoverableError(pos, "A parenthesized sort must have at least one sort parameter");
        return setPos(new Sort.Application(id, list, true), pos);
    }

    /** Reports a vertical tab or form feed between tokens (except with --relax), which is then read as
     *  white space, and a keyword that is not a colon followed by a simple symbol (#185) */
    @Override
    protected ILexToken getNextToken() throws ParserException {
        ILexToken token = super.getNextToken();
        if (badWhitespace != null) {
            IPos p = badWhitespace;
            badWhitespace = null;
            if (!smtConfig.relax) {
                int c = p.source() == null ? 0 : p.source().charAt(p.charStart());
                recoverableError(p, "Invalid character: ASCII(decimal) = " + c + "; it is read as white space");
            }
        }
        if (token instanceof IKeyword && !smtConfig.isOKKeyword(((IKeyword)token).value())) {
            recoverableError(token.pos(), "A keyword must be a colon followed by a simple symbol (not starting with a digit, not a reserved word): "
                    + ((IKeyword)token).value());
        }
        return token;
    }

    /** Reports a syntax error after which parsing goes on as if the text were legal */
    private void recoverableError(IPos pos, String msg) {
        commandHasError = true;
        lastError = smtConfig.log.logError(smtConfig.responseFactory.error(pos, msg));
    }

    /** Parses sequence of sorts up to a right-parenthesis, returning null with error messages
     * if an error occurs.
     */
    public /*@Nullable*/List<ISort> parseSortList(List<ISort.IParameter> parameters) throws IOException, ParserException {
        List<ISort> list = new LinkedList<ISort>();
        while (!isRP()) {
            if (isEOD()) {
                throw new ParserException(pos(currentPos()-1,currentPos()), "Unexpected end of data while parsing a sort");
            }
            ISort s = parseSort(parameters);
            list.add(s);
        }
        return list;
    }

    // See the documentation in the interface
    @Override
    public /*@Nullable*/IAttributeValue parseAttributeValue() throws IOException {
        return reported(this::attributeValue);
    }

    /** Parses an attribute value: the building-block form of {@link #parseAttributeValue()},
     *  which throws a ParserException, unreported, if the next tokens are not a valid attribute value */
    public IAttributeValue attributeValue() throws IOException, ParserException {
        if (!isLP()) {
            if (isRP()) {
                throw new ParserException(pos(currentPos()-1,currentPos()),
                        "Expected an attribute value here, instead of a )");
            }
            ILexToken t = getToken();
            if (t.isError()) {
                throw new ParserException(t.errorPos(), lexMessage(t));
            }
            if (t instanceof IKeyword) {
                throw error(t, "Expected an attribute value here, instead of a #");
            }
            checkNotReserved(t);
            if (t instanceof IAttributeValue) {
                IAttributeValue v = (IAttributeValue)t;
                return v;
            } else {
                throw error(t, "Expected an attribute value here, instead of a #");
            }
        } else {
            return (ISexpr.ISeq)parseSexpr();
        }
    }

    /** A symbol attribute value may not be a reserved word (the grammar says symbol) */
    private void checkNotReserved(ILexToken t) throws IOException, ParserException {
        if (t instanceof Symbol && smtConfig.isReservedWord(((Symbol)t).value())) {
            throw error(t.pos(), "A reserved word may not be used as a symbol here: " + t.toString());
        }
    }

    /** Parse an attribute (keyword with optional value), returning null with error messages
     * if an error occurs.
     */
    @Override
    public /*@Nullable*/IExpr.IAttribute<?> parseAttribute() throws IOException, ParserException {
        return parseAttributeRest(keyword());
    }

    /** Parses the (optional) value of an attribute whose keyword has already been parsed. */
    protected /*@Nullable*/IExpr.IAttribute<?> parseAttributeRest(IKeyword keyword) throws IOException, ParserException {
        if (isRP() || isEOD()) {
            return setPos(smtConfig.exprFactory.attribute(keyword),keyword.pos());
        }
        ILexToken n = peekToken();
        if (n instanceof IKeyword) {
            return setPos(smtConfig.exprFactory.attribute(keyword),keyword.pos());
        } else {
            if (!isLP()) {
                ILexToken t = getToken();
                if (t.isError()) throw new ParserException(t.errorPos(), lexMessage(t));
                checkNotReserved(t);
                if (t instanceof IAttributeValue) {
                    IAttributeValue v = (IAttributeValue)t;
                    return setPos(smtConfig.exprFactory.attribute(keyword,v),pos(keyword.pos(),v.pos()));
                } else {
                    throw new ParserException(t.pos(), "The value for the keyword " +
                            smtConfig.defaultPrinter.toString(keyword) + " is not a legal attribute value");
                }
            } else {
                ISexpr.ISeq value = (ISexpr.ISeq)parseSexpr();
                return setPos(smtConfig.exprFactory.attribute(keyword,value),pos(keyword.pos(),value.pos()));
            }
        }
    }

    /** Parse a sequence of attributes (keyword with optional value) terminated by a right parenthesis, returning null with error messages
     * if an error occurs.
     */
    public /*@Nullable*/List<IExpr.IAttribute<?>> parseAttributeSequence() throws IOException, ParserException {
        List<IExpr.IAttribute<?>> list = new LinkedList<IExpr.IAttribute<?>>();
        while (!isRP()) {
            if (isEOD()) {
                throw new ParserException(pos(currentPos()-1, currentPos()),
                        "Unexpected end of data while parsing attributes");
            }
            IExpr.IAttribute<?> attr = parseAttribute();
            list.add(attr);
        }
        return list;
    }

    /** Parses the attributes of an annotated term {@code (! t attr+)} up to the right parenthesis.
     * Like {@link #parseAttributeSequence()}, except that a {@code :pattern} value is parsed as
     * what SMT-LIB defines it to be, a parenthesized (possibly empty, per SMT-LIB 2.7) list of terms, giving an
     * {@link IExpr.IPatternTerms} -- the same representation the expression factory builds.
     * A {@code :pattern} value that is not a list is left for the TypeChecker to report.
     */
    public /*@Nullable*/List<IExpr.IAttribute<?>> parseTermAttributeSequence() throws IOException, ParserException {
        List<IExpr.IAttribute<?>> list = new LinkedList<IExpr.IAttribute<?>>();
        while (!isRP()) {
            if (isEOD()) {
                throw new ParserException(pos(currentPos()-1, currentPos()),
                        "Unexpected end of data while parsing attributes");
            }
            ILexToken n = peekToken();
            if (!(n instanceof IKeyword) || !Utils.PATTERN.equals(((IKeyword)n).value())) {
                list.add(parseAttribute());
                continue;
            }
            IKeyword keyword = keyword();
            if (!isLP()) {
                list.add(parseAttributeRest(keyword));
                continue;
            }
            ILexToken lp = parseLP();
            List<IExpr> terms = new LinkedList<IExpr>();
            while (!isRP()) {
                if (isEOD()) {
                    throw new ParserException(pos(currentPos()-1, currentPos()),
                            "Unexpected end of data while parsing a pattern");
                }
                terms.add(expr());
            }
            ILexToken rp = parseRP();
            IExpr.IPatternTerms value = setPos(smtConfig.exprFactory.patternTerms(terms), pos(lp.pos(), rp.pos()));
            list.add(setPos(smtConfig.exprFactory.attribute(keyword, value), pos(keyword.pos(), rp.pos())));
        }
        return list;
    }

    /** Parses a logic definition (including beginning and ending parentheses, returning null
     * with error messages if it fails; only part of the checking of the contents is
     * performed in this call (the rest is done in loadLogic).
     */
    @Override
    public /*@Nullable*/ ILogic parseLogic() throws IOException {
        return reported(this::logic);
    }

    /** The body of {@link #parseLogic()}, which throws a ParserException, unreported */
    private ILogic logic() throws IOException, ParserException {
        ILexToken lp = parseLP();
        ISymbol sym = parseSymbol();
        if (!Utils.LOGIC.equals(sym.value())) {
            throw new ParserException(sym.pos(),
                    "Faulty logic definition: should have the keyword '" + Utils.LOGIC + "' as the first token");
        }
        ISymbol name = parseSymbol();
        List<IAttribute<?>> attributes = parseAttributeSequence();
        parseRP();
        if (!isEOD()) {
            throw new ParserException(pos(lp.pos().charStart(),currentPos()),
                    "Expected the end of file after the right parenthesis");
        }
        String clazzName = "org.smtlib.logic." + name;
        try {
            @SuppressWarnings("unchecked")
            Class<? extends ILogic> clazz = (Class<? extends ILogic>)Class.forName(clazzName);
            Constructor<? extends ILogic> con = clazz.getConstructor(SMT.Configuration.class,ISymbol.class,Collection.class);
            return con.newInstance(smtConfig,name,attributes);
        } catch (ClassNotFoundException e) {
            // No class: an unrestricted logic. Whether that may be used is Utils.findLogic's decision.
        } catch (NoSuchMethodException e) {
            // error - the class must have the right constructor
            throw error(pos(lp.pos().charStart(),currentPos()),
                    "The constructor for the class " + clazzName + " does not have a constructor with the correct argument types");
        } catch (IllegalAccessException e) {
            // error - could not create a new instance
            throw error(pos(lp.pos().charStart(),currentPos()),
                    "An exception occurred when instantiating class " + clazzName + ": " + e);
        } catch (InstantiationException e) {
            // error - could not create a new instance
            throw error(pos(lp.pos().charStart(),currentPos()),
                    "An exception occurred when instantiating class " + clazzName + ": " + e);
        } catch (InvocationTargetException e) {
            // error - could not create a new instance
            throw error(pos(lp.pos().charStart(),currentPos()),
                    "An exception occurred when instantiating class " + clazzName + ": " + e);
        }
        return smtConfig.exprFactory.logic(name, attributes);
    }

    /** Parses a theory definition (including beginning and ending parentheses, returning null
     * with error messages if it fails; only part of the checking of the contents is
     * performed in this call (the rest is done in loadTheory).
     */
    @Override
    public /*@Nullable*/ ITheory parseTheory() throws IOException {
        return reported(this::theory);
    }

    /** The body of {@link #parseTheory()}, which throws a ParserException, unreported */
    private ITheory theory() throws IOException, ParserException {
        ILexToken lp = parseLP();
        ISymbol sym = parseSymbol();
        if (!Utils.THEORY.equals(sym.value())) {
            throw new ParserException(sym.pos(),
                    "Faulty theory definition: should have the keyword '" + Utils.THEORY + "' as the first token");
        }
        ISymbol name = parseSymbol();
        List<IAttribute<?>> attributes = parseAttributeSequence();
        parseRP();
        if (!isEOD()) {
            throw new ParserException(pos(lp.pos().charStart(),currentPos()),
                    "Expected the end of file after the right parenthesis");
        }
        return smtConfig.exprFactory.theory(name, attributes);
    }

    /** Parses a parenthesized list of terms, as returned by a get-assertions response. */
    public List<IExpr> parseAssertionList() throws IOException, ParserException {
        return parseList(this::expr, "assertion", true);
    }

    /** Parses a parenthesized list of terms, as returned by a get-unsat-assumptions response. */
    public List<IExpr> parseTermList() throws IOException, ParserException {
        return parseList(this::expr, "term", true);
    }

    /** Parses a parenthesized list of names, as returned by a get-unsat-core response. */
    public List<ISymbol> parseSymbolList() throws IOException, ParserException {
        return parseList(this::parseSymbol, "name", true);
    }

    /** Parses one {@code (term value)} pair, as found in a get-value response. */
    public IResponse.IPair<IExpr,IExpr> parseValuePair() throws IOException, ParserException {
        parseLP();
        IExpr term = expr();
        IExpr value = expr();
        parseRP();
        return smtConfig.responseFactory.pair(term, value);
    }

    /** Parses a parenthesized list of {@code (term value)} pairs, as returned by a
     *  get-value response. */
    public List<IResponse.IPair<IExpr,IExpr>> parseValueList() throws IOException, ParserException {
        return parseList(this::parseValuePair, "value pair", false);
    }

    /** Parses one {@code (symbol bool)} pair, as found in a get-assignment response. */
    public IResponse.IPair<ISymbol,Boolean> parseAssignmentPair() throws IOException, ParserException {
        parseLP();
        ISymbol sym = parseSymbol();
        ISymbol val = parseSymbol();
        parseRP();
        if (!val.value().equalsIgnoreCase("true") && !val.value().equalsIgnoreCase("false")) {
            throw new ParserException(val.pos(), "Expected 'true' or 'false' here, not '" + val.value() + "'");
        }
        return smtConfig.responseFactory.pair(sym, Boolean.valueOf(val.value()));
    }

    /** Parses a parenthesized list of {@code (symbol bool)} pairs, as returned by a
     *  get-assignment response. */
    public List<IResponse.IPair<ISymbol,Boolean>> parseAssignmentList() throws IOException, ParserException {
        return parseList(this::parseAssignmentPair, "assignment", true);
    }

    /** The start of the error message for solver text that is not SMT-LIB (see parseResponse) */
    public static final String UNEXPECTED_RESPONSE = "Unexpected response from the solver: ";

    /** Converts a solver's reply text into a response; text that is not SMT-LIB becomes an error response. */
    @Override
    public IResponse parseResponse(String response) throws IOException {
        IResponse.IFactory f = smtConfig.responseFactory;
        response = response.trim();
        if ("".equals(response)) return f.empty();
        if ("success".equals(response)) return f.success();
        if ("sat".equals(response)) return f.sat();
        if ("unsat".equals(response)) return f.unsat();
        if ("unknown".equals(response)) return f.unknown();
        if ("unsupported".equals(response)) return f.unsupported();
        if ("true".equals(response)) return smtConfig.exprFactory.symbol("true");
        if ("false".equals(response)) return smtConfig.exprFactory.symbol("false");
        // Text that is not SMT-LIB (e.g. bitwuzla's "[error] ...") does not parse (#118); the
        // whole reply is then the error (#148)
        ISexpr sexpr;
        try {
            sexpr = parseSexpr();
        } catch (ParserException e) {
            return f.error(UNEXPECTED_RESPONSE + response);
        }
        if (sexpr instanceof ISexpr.ISeq) {
            List<ISexpr> list = ((ISexpr.ISeq)sexpr).sexprs();
            if (list.size() >= 2) {
                if (list.get(0) instanceof ISymbol && ((ISymbol)list.get(0)).value().equals("error") && list.get(1) instanceof IStringLiteral) {
                    return f.error(((IStringLiteral)list.get(1)).value());
                }
            }
            List<IAttribute<?>> attributes = attributeList(list);
            if (attributes != null) return f.get_info_response(attributes);
        }
        return sexpr;
        //return f.error("Could not translate response: " + response);
    }

    /** The attributes of a get-info reply, each a keyword with an optional value, or null if the
     *  list is not of that form */
    private /*@Nullable*/ List<IAttribute<?>> attributeList(List<ISexpr> list) {
        if (list.isEmpty()) return null;
        List<IAttribute<?>> attributes = new LinkedList<IAttribute<?>>();
        for (int i = 0; i < list.size(); i++) {
            if (!(list.get(i) instanceof IKeyword)) return null;
            IKeyword key = (IKeyword)list.get(i);
            if (i + 1 < list.size() && !(list.get(i + 1) instanceof IKeyword)) {
                // Not a keyword, so a list, symbol or literal: an attribute value
                attributes.add(smtConfig.exprFactory.attribute(key, (IAttributeValue)list.get(++i)));
            } else {
                attributes.add(smtConfig.exprFactory.attribute(key));
            }
        }
        return attributes;
    }

    /** Positions node from lp through rp and returns it, so that it holds the tokens between them that no
     *  child holds; for a command's parse method that builds a node of its own (#92) */
    public <T extends IPos.IPosable> T setPos(T node, ILexToken lp, ILexToken rp) {
        return setPos(node, pos(lp.pos().charStart(), rp.pos().charEnd()));
    }

    /** Parses a left parenthesis, returning null and emitting an error message
     *  if there isn't one (and the next token is not consumed)
     */
    public /*@Nullable*/ILexToken parseLP() throws IOException, ParserException {
        ILexToken token = peekToken();
        if (token.isLP()) return getToken();
        throw error(token, "Expected a left parenthesis here, instead of a #");
    }

    /** Parses a right parenthesis, returning null and emitting an error message
     *  if there isn't one (and the next token is not consumed)
     */
    public /*@Nullable*/ILexToken parseRP() throws IOException, ParserException {
        ILexToken token = peekToken();
        if (token.isRP()) return getToken();
        throw error(token, "Expected a right parenthesis here, instead of a #");
    }

    /** Runs one parse for an entry point (see IParser): a ParserException is reported, once, through
     *  the log and as lastError(), and the result is then null */
    private /*@Nullable*/ <T> T reported(IParser.ElementParser<T> parse) throws IOException {
        try {
            return parse.parse();
        } catch (ParserException e) {
            report(e);
            return null;
        }
    }

    /** Reports a ParserException through the log and as lastError(); an exception without a message
     *  stands for an error already reported */
    private void report(ParserException e) {
        if (e.getMessage() != null) lastError = smtConfig.log.logError(smtConfig.responseFactory.error(e.pos(), e.getMessage()));
    }

    /** The message of a lexical error token (the Lexer reports nothing itself, #148) */
    static String lexMessage(ILexToken token) {
        return token instanceof org.smtlib.IExpr.IError ? ((org.smtlib.IExpr.IError)token).value() : "Invalid token";
    }

    /** Creates a ParserException with the given position and message; callers should throw the result. */
    public ParserException error(/*@Nullable*//*@ReadOnly*/IPos pos, String msg) {
        return new ParserException(pos, msg);
    }

    /** Creates a ParserException from the given token and message; callers should throw the result.
     *  If the token is a lexical error token, the exception carries the lexer's message instead. */
    public ParserException error(ILexToken token, String msg) {
        if (token.isError()) return new ParserException(token.errorPos(), lexMessage(token));
        // "... not a #": the end of input is not "a eod"
        if (token.isEOD()) msg = msg.replace("a #", "the end of input");
        return new ParserException(token.pos(), msg.replace("#", token.kind()));
    }

    /** Parses a single match case: "(pattern term)" */
    public IExpr.IMatchCase parseMatchCase() throws IOException, ParserException {
        ILexToken lp = parseLP();
        IExpr.IPattern pattern = parsePattern();
        IExpr body = expr();
        ILexToken rp = parseRP();
        return setPos(smtConfig.exprFactory.matchCase(pattern, body), pos(lp.pos(), rp.pos()));
    }

    /** Parses a match pattern: either a bare symbol (or wildcard _) or "(symbol symbol*)" where params may include _ */
    public IExpr.IPattern parsePattern() throws IOException, ParserException {
        if (!isLP()) {
            ISymbol sym = parsePatternSymbol();
            return setPos(smtConfig.exprFactory.pattern(sym, new LinkedList<>()), sym.pos());
        } else {
            ILexToken lp = parseLP();
            ISymbol constructor = parseSymbol();
            List<ISymbol> params = new LinkedList<>();
            while (!isRP() && !isEOD()) {
                params.add(parsePatternSymbol());
            }
            ILexToken rp = parseRP();
            IPos pos = pos(lp.pos(), rp.pos());
            if (!params.isEmpty()) return setPos(smtConfig.exprFactory.pattern(constructor, params), pos);
            // (c) is not a pattern; reported (a warning with --relax), then kept so that type checking
            // reports it too (or, with --relax, accepts it for a nullary constructor)
            if (smtConfig.relax) {
                smtConfig.log.logWarning(pos, "A parenthesized pattern should have at least one variable: ("
                        + smtConfig.defaultPrinter.toString(constructor) + ")");
            } else {
                recoverableError(pos, "A parenthesized pattern must have at least one variable");
            }
            return setPos(new SMTExpr.Pattern(constructor, params, true), pos);
        }
    }

    /** Parses a symbol in pattern position: accepts _ as a wildcard (reserved elsewhere) */
    private Symbol parsePatternSymbol() throws IOException, ParserException {
        ILexToken token = peekToken();
        if (token instanceof Symbol && Utils.WILDCARD.equals(((Symbol)token).value())) {
            return (Symbol) getToken();
        }
        return parseSymbol();
    }
}
