/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.sexpr;

import java.io.*;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.util.List;

import org.smtlib.*;
import org.smtlib.ICommand.IScript;
import org.smtlib.IExpr.*;
import org.smtlib.IResponse.IAssertionsResponse;
import org.smtlib.IResponse.IAssignmentResponse;
import org.smtlib.IResponse.IAttributeList;
import org.smtlib.IResponse.IProofResponse;
import org.smtlib.IResponse.IUnsatCoreResponse;
import org.smtlib.IResponse.IValueResponse;
import org.smtlib.ISort.IAbbreviation;
import org.smtlib.ISort.IApplication;
import org.smtlib.ISort.IFamily;
import org.smtlib.ISort.IFcnSort;
import org.smtlib.ISort.IParameter;

/** This class writes out SMT-LIB ASTs as concrete S-expression syntax; aside from white space
 * between tokens it should simply reverse what the Parser class does.  */
public class Printer implements IPrinter, org.smtlib.IVisitor</*@Nullable*/ Void> {

    /** The Configuration whose rules (e.g. string-literal quoting -- see {@link
     *  #visit(IStringLiteral)} -- which is version-dependent) this Printer instance
     *  follows. Issue #22: used to be a single static field shared by every Printer
     *  instance process-wide, so constructing a second Configuration anywhere in the
     *  process silently repointed every other Printer's quoting rules at the new
     *  instance's settings. Now set once per instance, at construction, like the
     *  writer itself. */
    protected final SMT.Configuration smtConfig;

    /** The writer to write text to */
    /*@Nullable*/ protected Writer w;

    /** The writer to write text to */
    public Writer writer() { return w; }

    /** The system-dependent line termination */
    static public final String eol = System.getProperty("line.separator");

    /** Creates a printer object that follows the given Configuration's rules. */
    public Printer(SMT.Configuration smtConfig, Writer w) {
        this.smtConfig = smtConfig;
        this.w = w;
    }

    /** Appends a string to the writer, converting any IOException to VisitorException. */
    protected void append(String s) throws IVisitor.VisitorException {
        try { w.append(s); } catch (IOException ex) { throw new IVisitor.VisitorException(ex); }
    }

    // The structure of what is printed, for a subclass that lays it out (SourcePrinter); here each
    // writes its text

    /** Begins a list */
    protected void open() throws IVisitor.VisitorException { append("("); }

    /** Ends a list */
    protected void close() throws IVisitor.VisitorException { append(")"); }

    /** Separates two elements of a list */
    protected void space() throws IVisitor.VisitorException { append(" "); }

    /** Prints an atom: a symbol, keyword, literal or other token */
    protected void atom(String s) throws IVisitor.VisitorException { append(s); }

    /** Flushes the writer, converting any IOException to VisitorException. */
    protected void flush() throws IVisitor.VisitorException {
        try { w.flush(); } catch (IOException ex) { throw new IVisitor.VisitorException(ex); }
    }

    @Override
    public Printer newPrinter(Writer w) {
        return new Printer(smtConfig, w);
    }

    /** Prints the argument to the receiver */
    @Override
    public <T extends INode> void print(T expr) throws IVisitor.VisitorException {
        expr.accept(this);
    }

    /** Returns the argument as a String using a Printer of the same type as the receiver,
     * but does not modify the receiver.
     */
    @Override
    public <T extends INode> String toString(T expr) {
        try {
            StringWriter sw = new StringWriter();
            expr.accept(new Printer(smtConfig, sw)); // FIXME = should be same type as receiver
            return sw.toString();
        } catch (IVisitor.VisitorException e) {
            return "<<ERROR: " + e.getMessage() + ">>";
        }
    }

    /** Writes the given expression and outputs as a String, following the given
     *  Configuration's rules (e.g. string-literal quoting). */
    static public <T extends INode> String write(SMT.Configuration smtConfig, T e) {
        try {
            StringWriter w = new StringWriter();
            e.accept(new Printer(smtConfig, w));
            return w.toString();
        } catch (IVisitor.VisitorException ex) {
            return "<<ERROR: " + ex.getMessage() + ">>";
        }
    }

    /** Writes the given expression to the given writer, following the given
     *  Configuration's rules. */
    static public <T extends INode> void write(SMT.Configuration smtConfig, Writer w, T e) throws IVisitor.VisitorException {
        Printer p = new Printer(smtConfig, w);
        e.accept(p);
        p.flush();
    }

    /** Writes the given expression to the given stream, following the given
     *  Configuration's rules. */
    static public <T extends INode> void write(SMT.Configuration smtConfig, PrintStream w, T e) throws IVisitor.VisitorException {
        Writer wr = new OutputStreamWriter(w);
        Printer p = new Printer(smtConfig, wr);
        e.accept(p);
        p.flush();
    }

    /*@Nullable*/
    @Override
    public Void visit(INumeral e) throws IVisitor.VisitorException {
        atom(e.value().toString());
        return null;
    }

    /*@Nullable*/
    @Override
    public Void visit(ISymbol e) throws IVisitor.VisitorException {
        // toString()/originalString is trusted whenever it's already valid, re-parseable
        // syntax: either it's already bar-quoted (from parsing bar-quoted source text --
        // preserved as-is even if the bars weren't strictly necessary, e.g. a deliberately
        // quoted |a|), or it needs no quoting at all. Only synthesized fresh from value()
        // when neither holds: a symbol built programmatically from a raw string with a
        // space or other symbol-breaking character has no bars in originalString at all
        // (originalString == value() unquoted), which would otherwise print unparseable
        // output.
        String orig = e.toString();
        if (org.smtlib.impl.SMTExpr.Symbol.isBarQuoted(orig) || !needsBarQuoting(e.value())) {
            atom(orig);
        } else {
            atom("|" + e.value() + "|");
        }
        return null;
    }

    /** True if a bare (unquoted) symbol cannot represent this value: it's empty, starts
     *  with a digit, or contains a character outside the simple-symbol charset (ASCII letters,
     *  digits, and {@code ~!@$%^&*_-+=<>.?/}) -- per the SMT-LIB grammar for
     *  {@code <simple_symbol>}, such a value needs {@code |...|} bar-quoting to print as
     *  valid, re-parseable syntax. */
    private static boolean needsBarQuoting(String v) {
        if (v.isEmpty()) return true;
        if (v.charAt(0) >= '0' && v.charAt(0) <= '9') return true;
        for (int i = 0; i < v.length(); i++) {
            char c = v.charAt(i);
            // ASCII only: non-ASCII letters and digits are not simple-symbol characters
            if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) continue;
            if ("~!@$%^&*_-+=<>.?/".indexOf(c) >= 0) continue;
            return true;
        }
        return false;
    }

    /*@Nullable*/
    @Override
    public Void visit(IDecimal e) throws IVisitor.VisitorException {
        // A decimal always has a '.', even when built from an integral value
        String v = e.value().toPlainString();
        atom(v.indexOf('.') < 0 ? v + ".0" : v);
        return null;
    }

    @Override
    public Void visit(IBinaryLiteral e) throws IVisitor.VisitorException {
        atom("#b" + e.value());
        return null;
    }

    @Override
    public Void visit(IHexLiteral e) throws IVisitor.VisitorException {
        atom("#x" + e.value());
        return null;
    }

    /*@Nullable*/
    @Override
    public Void visit(IStringLiteral e) throws IVisitor.VisitorException {
        atom(smtConfig.utils.quote(e.value()));
        return null;
    }

    /*@Nullable*/
    @Override
    public Void visit(IKeyword e) throws IVisitor.VisitorException {
        atom(e.value());
        return null;
    }

    /*@Nullable*/
    @Override
    public Void visit(org.smtlib.IExpr.IError e) throws IVisitor.VisitorException {
        open(); atom("error"); space();
        atom(smtConfig.utils.quote(e.value()));
        close();
        return null;
    }

    @Override
    public Void visit(IParameterizedIdentifier e) throws IVisitor.VisitorException {
        open(); atom(Utils.PARAM); space();
        e.headSymbol().accept(this);
        for (IExpr.IIndex idx: e.indices()) {
            space();
            idx.accept(this);
        }
        close();
        return null;
    }

    @Override
    public Void visit(IAsIdentifier e) throws IVisitor.VisitorException {
        open(); atom(Utils.AS); space();
        e.head().accept(this);
        space();
        e.qualifier().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IFcnExpr e) throws IVisitor.VisitorException {
        open();
        e.head().accept(this);
        for (IExpr a: e.args()) {
            space();
            if (a != null) a.accept(this);
            else atom("???");
        }
        close();
        return null;
    }

    @Override
    public Void visit(IForall e) throws IVisitor.VisitorException {
        open(); atom(Utils.FORALL); space();
        list(e.parameters(), a -> a.accept(this));
        space();
        e.expr().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IExists e) throws IVisitor.VisitorException {
        open(); atom(Utils.EXISTS); space();
        list(e.parameters(), a -> a.accept(this));
        space();
        e.expr().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(ILambda e) throws IVisitor.VisitorException {
        open(); atom(Utils.LAMBDA); space();
        list(e.parameters(), a -> a.accept(this));
        space();
        e.expr().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(ILet e) throws IVisitor.VisitorException {
        open(); atom(Utils.LET); space();
        list(e.bindings(), a -> a.accept(this));
        space();
        e.expr().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IExpr.IMatch e) throws IVisitor.VisitorException {
        open(); atom("match"); space();
        e.expr().accept(this);
        space();
        list(e.cases(), mc -> mc.accept(this));
        close();
        return null;
    }

    @Override
    public Void visit(IExpr.IMatchCase e) throws IVisitor.VisitorException {
        open();
        e.pattern().accept(this);
        space();
        e.body().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IExpr.IPattern e) throws IVisitor.VisitorException {
        if (!e.parenthesized()) {
            e.constructor().accept(this);
        } else {
            open();
            e.constructor().accept(this);
            for (IExpr.ISymbol v : e.params()) {
                space();
                v.accept(this);
            }
            close();
        }
        return null;
    }

    @Override
    public Void visit(IExpr.IPatternTerms e) throws IVisitor.VisitorException {
        open();
        boolean first = true;
        for (IExpr t: e.terms()) {
            if (!first) space();
            first = false;
            t.accept(this);
        }
        close();
        return null;
    }

    @Override
    public Void visit(IAttribute<? extends IAttributeValue> e) throws IVisitor.VisitorException {
        /*@Nullable*/IAttributeValue o;
        e.keyword().accept(this);
        if ((o=e.attrValue()) != null) {
            space();
            o.accept(this);
        }
        return null;
    }

    @Override
    public Void visit(IAttributedExpr e) throws IVisitor.VisitorException {
        open(); atom(Utils.ATTRIBUTE); space();
        e.expr().accept(this);
        for (IAttribute<?> a: e.attributes()) {
            space();
            a.accept(this);
        }
        close();
        return null;
    }

    @Override
    public Void visit(IDeclaration e) throws IVisitor.VisitorException {
        open();
        e.parameter().accept(this);
        space();
        e.sort().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IExpr.IFunctionDeclaration e) throws IVisitor.VisitorException {
        open();
        e.symbol().accept(this);
        space();
        list(e.parameters(), d -> d.accept(this));
        space();
        e.sort().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IExpr.ISortDeclaration e) throws IVisitor.VisitorException {
        open();
        e.symbol().accept(this);
        space();
        e.arity().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IExpr.ISelector e) throws IVisitor.VisitorException {
        open();
        e.symbol().accept(this);
        space();
        e.sort().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IExpr.IConstructor e) throws IVisitor.VisitorException {
        open();
        e.symbol().accept(this);
        for (IExpr.ISelector s : e.selectors()) { space(); s.accept(this); }
        close();
        return null;
    }

    @Override
    public Void visit(IBinding e) throws IVisitor.VisitorException {
        open();
        e.parameter().accept(this);
        space();
        e.expr().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IScript e) throws IVisitor.VisitorException {
        IStringLiteral filename = e.filename();
        List<ICommand> commands = e.commands();
        if (filename != null) {
            filename.accept(this);
        } else if (commands != null) {
            open();
            append(eol);
            for (ICommand c: commands) {
                c.accept(this);
                append(eol);
                flush();
            }
            close();
        } else {
            atom("\"<ERROR: Script has no content>\"");
        }
        return null;
    }

    /** A printer that prints a script's commands one per line, numbered. */
    public static class WithLines extends Printer {

        /** Creates a printer object that follows the given Configuration's rules. */
        public WithLines(SMT.Configuration smtConfig, Writer w) {
            super(smtConfig, w);
        }

        @Override
        public WithLines newPrinter(Writer w) {
            return new WithLines(smtConfig, w);
        }

        /** Writes the given expression to the given writer, following the given
         *  Configuration's rules. */
        static public <T extends INode> void write(SMT.Configuration smtConfig, Writer w, T e) throws IVisitor.VisitorException {
            WithLines p = new WithLines(smtConfig, w);
            e.accept(p);
            p.flush();
        }

        /** Writes the given expression to the given stream, following the given
         *  Configuration's rules. */
        static public <T extends INode> void write(SMT.Configuration smtConfig, PrintStream w, T e) throws IVisitor.VisitorException {
            write(smtConfig, new OutputStreamWriter(w), e);
        }

        @Override
        public Void visit(IScript e) throws IVisitor.VisitorException {
            int n = 0;
            IStringLiteral filename = e.filename();
            List<ICommand> commands = e.commands();
            if (filename != null) {
                filename.accept(this);
            } else if (commands != null) {
                open();
                append(eol);
                for (ICommand c: commands) {
                    atom((++n) + ": ");
                    c.accept(this);
                    append(eol);
                    flush();
                }
                close();
            } else {
                atom("\"<ERROR: Script has no content>\"");
            }
            return null;
        }


    }

    /** Functional interface for the argument-printing lambda passed to {@link #printCommand}. */
    @FunctionalInterface
    protected interface PrintArgs {
        /** Prints the arguments. */
        void run() throws IVisitor.VisitorException;
    }

    /** Prints {@code (commandName() args)} — the space between name and args is emitted here,
     *  so the {@code args} lambda should not prepend one. Subclasses may override to
     *  change the overall command format. */
    protected Void printCommand(ICommand e, PrintArgs args) throws IVisitor.VisitorException {
        open(); atom(e.commandName()); space();
        args.run();
        close();
        return null;
    }

    /** Prints a no-argument command: {@code (commandName())}. Subclasses may override to change format. */
    protected Void printCommand(ICommand e) throws IVisitor.VisitorException {
        open(); atom(e.commandName()); close();
        return null;
    }

    /** Fallback for extension command types not covered by a specific visit method;
     *  uses reflection to invoke {@code write(Printer)} on the command object. */
    @Override
    public Void visit(ICommand e) throws IVisitor.VisitorException {
        Class<?> clazz = e.getClass();
        try {
            Method m = clazz.getMethod("write", Printer.class);
            m.invoke(e, this);
        } catch (IllegalAccessException ex) {
            throw new IVisitor.VisitorException(e instanceof IPos.IPosable ? ((IPos.IPosable)e).pos() : null,
                    ex);
        } catch (InvocationTargetException ex) {
            throw new IVisitor.VisitorException(e instanceof IPos.IPosable ? ((IPos.IPosable)e).pos() : null,
                    ex.getTargetException());
        } catch (NoSuchMethodException ex) {
            throw new IVisitor.VisitorException(
                    null, "No write method for " + clazz + " and " + this.getClass());
        }
        return null;
    }

    @Override
    public Void visit(ICommand.Iassert e) throws IVisitor.VisitorException {
        return printCommand(e, () -> e.expr().accept(this));
    }

    @Override
    public Void visit(ICommand.Icheck_sat e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Icheck_sat_assuming e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            list(e.terms(), x -> x.accept(this));
        });
    }

    @Override
    public Void visit(ICommand.Ideclare_const e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            e.symbol().accept(this);
            space();
            e.resultSort().accept(this);
        });
    }

    @Override
    public Void visit(ICommand.Ideclare_datatype e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            e.sortDeclaration().symbol().accept(this);
            space();
            e.datatype().accept(this);
        });
    }

    @Override
    public Void visit(ICommand.Ideclare_datatypes e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            list(e.sortDeclarations(), sd -> sd.accept(this));
            space();
            list(e.datatypes(), dt -> dt.accept(this));
        });
    }

    @Override
    public Void visit(ICommand.Ideclare_fun e) throws IVisitor.VisitorException {
        // the experimental (--relax) forms: "f (S*) R attribute*" and "par (P+) (f S* R attribute*)"
        return printCommand(e, () -> {
            List<ISort.IParameter> params = e.parameters();
            if (params != null) {
                atom("par"); space();
                list(params, x -> x.accept(this));
                space(); open();
                e.symbol().accept(this);
                for (ISort sort: e.argSorts()) {
                    space();
                    sort.accept(this);
                }
            } else {
                e.symbol().accept(this);
                space();
                list(e.argSorts(), x -> x.accept(this));
            }
            space();
            e.resultSort().accept(this);
            for (IExpr.IAttribute<?> a: e.attributes()) {
                space();
                a.accept(this);
            }
            if (params != null) close();
        });
    }

    @Override
    public Void visit(ICommand.Ideclare_sort e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            e.sortSymbol().accept(this);
            space();
            e.arity().accept(this);
        });
    }

    @Override
    public Void visit(ICommand.Ideclare_sort_parameter e) throws IVisitor.VisitorException {
        return printCommand(e, () -> e.sortSymbol().accept(this));
    }

    @Override
    public Void visit(ICommand.Idefine_const e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            e.symbol().accept(this);
            space();
            e.resultSort().accept(this);
            space();
            e.expression().accept(this);
        });
    }

    @Override
    public Void visit(ICommand.Idefine_fun e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            e.symbol().accept(this);
            space();
            list(e.parameters(), d -> d.accept(this));
            space();
            e.resultSort().accept(this);
            space();
            e.expression().accept(this);
        });
    }

    @Override
    public Void visit(ICommand.Idefine_fun_rec e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            e.symbol().accept(this);
            space();
            list(e.parameters(), d -> d.accept(this));
            space();
            e.resultSort().accept(this);
            space();
            e.expression().accept(this);
        });
    }

    @Override
    public Void visit(ICommand.Idefine_funs_rec e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            list(e.declarations(), d -> d.accept(this));
            space();
            list(e.bodies(), body -> body.accept(this));
        });
    }

    @Override
    public Void visit(ICommand.Idefine_sort e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            e.sortSymbol().accept(this);
            space();
            list(e.parameters(), d -> d.accept(this));
            space();
            e.expression().accept(this);
        });
    }

    @Override
    public Void visit(ICommand.Iecho e) throws IVisitor.VisitorException {
        return printCommand(e, () -> e.arg().accept(this));
    }

    /** A comment is never "(commandName args)" S-expression syntax to begin with, so this
     *  doesn't go through {@code printCommand()} like every other command here -- instead
     *  it's printed directly, now that Comment is a real, typed command rather than going
     *  through the generic {@code visit(ICommand)} fallback's reflection-based {@code
     *  write()} lookup (see issue #115; this logic used to live in a {@code write()}
     *  override on {@code C_comment} itself, invoked only via that reflection call --
     *  moved here instead, so printing for every command, including this one, lives in
     *  exactly one place: Printer's own typed {@code visit()} methods).
     *  <p>
     *  Text taken from a real script is always already well-formed this way (every line,
     *  including a multi-line block's continuation lines, already carries its own leading
     *  {@code ;} in the source, so it prints back out verbatim, byte for byte) -- but text
     *  supplied directly via the public API might have an embedded newline with no {@code
     *  ;} on the continuation line, which would silently end the comment there and let the
     *  continuation be re-parsed as code. So each line is checked, and given its own {@code
     *  ;} if it doesn't already have one and isn't just blank. Comments taken from before
     *  a command always already end with a newline (a {@code ;} comment can't share a line
     *  with whatever follows it) -- but text supplied directly via the public API might not.
     *  Printing without a final newline would risk whatever gets printed right after
     *  landing on the same line and being silently swallowed by this comment (since {@code
     *  ;} consumes to end of line), so one is always guaranteed here regardless. */
    @Override
    public Void visit(ICommand.Icomment e) throws IVisitor.VisitorException {
        String text = e.text();
        try {
            String[] lines = text.split("\r\n|\n", -1);
            for (int i = 0; i < lines.length; i++) {
                if (i > 0) writer().append("\n");
                String line = lines[i];
                String trimmed = line.trim();
                if (!trimmed.isEmpty() && !trimmed.startsWith(";")) writer().append(";");
                writer().append(line);
            }
            if (!text.endsWith("\n")) writer().append("\n");
        } catch (java.io.IOException ex) {
            throw new IVisitor.VisitorException(e instanceof IPos.IPosable ? ((IPos.IPosable)e).pos() : null, ex);
        }
        return null;
    }

    @Override
    public Void visit(ICommand.Iexit e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Iget_assertions e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Iget_assignment e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Iget_info e) throws IVisitor.VisitorException {
        return printCommand(e, () -> e.infoflag().accept(this));
    }

    @Override
    public Void visit(ICommand.Iget_model e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Iget_option e) throws IVisitor.VisitorException {
        return printCommand(e, () -> e.option().accept(this));
    }

    @Override
    public Void visit(ICommand.Iget_proof e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Iget_unsat_assumptions e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Iget_unsat_core e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Iget_value e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            list(e.exprs(), x -> x.accept(this));
        });
    }

    @Override
    public Void visit(ICommand.Ipop e) throws IVisitor.VisitorException {
        return printCommand(e, () -> e.number().accept(this));
    }

    @Override
    public Void visit(ICommand.Ipush e) throws IVisitor.VisitorException {
        return printCommand(e, () -> e.number().accept(this));
    }

    @Override
    public Void visit(ICommand.Ireset e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Ireset_assertions e) throws IVisitor.VisitorException {
        return printCommand(e);
    }

    @Override
    public Void visit(ICommand.Iset_info e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            e.infoflag().accept(this);
            space();
            e.value().accept(this);
        });
    }

    @Override
    public Void visit(ICommand.Iset_logic e) throws IVisitor.VisitorException {
        return printCommand(e, () -> e.logic().accept(this));
    }

    @Override
    public Void visit(ICommand.Iset_option e) throws IVisitor.VisitorException {
        return printCommand(e, () -> {
            e.option().accept(this);
            space();
            e.value().accept(this);
        });
    }

    @Override
    public Void visit(IFamily s) throws IVisitor.VisitorException {
        // A sort family is referenced by its bare identifier; the full
        // (declare-sort name arity) syntax is printed separately by
        // visit(ICommand.Ideclare_sort), never by way of an IFamily.
        s.identifier().accept(this);
        return null;
    }

    @Override
    public Void visit(IAbbreviation s) throws IVisitor.VisitorException {
        open();
        s.identifier().accept(this);
        space();
        list(s.parameters(), p -> p.accept(this));
        space();
        s.sortExpression().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IApplication s) throws IVisitor.VisitorException {
        if (!s.parenthesized()) {
            s.family().accept(this);
        } else {
            open();
            s.family().accept(this);
            for (ISort ss: s.parameters()) {
                space();
                ss.accept(this);
            }
            close();
        }
        return null;
    }

    @Override
    public Void visit(IFcnSort s) throws IVisitor.VisitorException {
        // The SMT-LIB 2.7 (HO-Core) map sort (-> A B C); a constant's is just its sort
        if (s.argSorts().length == 0) {
            s.resultSort().accept(this);
            return null;
        }
        open(); atom("->");
        for (ISort ss: s.argSorts()) {
            space();
            ss.accept(this);
        }
        space();
        s.resultSort().accept(this);
        close();
        return null;
    }

    @Override
    public Void visit(IParameter s) throws IVisitor.VisitorException {
        s.symbol().accept(this);
        return null;
    }

    @Override
    public Void visit(ILogic s) throws IVisitor.VisitorException {
        open(); atom("logic"); space();
        s.logicName().accept(this);
        for (IAttribute<?> attr: s.attributeList()) {
            space();
            attr.accept(this);
        }
        close();
        return null;
    }

    @Override
    public Void visit(ITheory s) throws IVisitor.VisitorException {
        open(); atom("theory"); space();
        s.theoryName().accept(this);
        for (IAttribute<?> attr: s.attributeList()) {
            space();
            attr.accept(this);
        }
        close();
        return null;
    }

    @Override
    public Void visit(IResponse e) throws IVisitor.VisitorException {
        // ISexpr.ISeq/IToken now dispatch directly to their own visit() overloads below;
        // anything reaching here is a genuinely unexpected kind of IResponse.
        throw new VisitorException(null,"Undelegated IResponse in Printer for " + e.getClass());
    }

    /** Utility function to create an exception using the message from the first argument and the
     * position from the second, if it is IPosable.
     */
    public IVisitor.VisitorException exc(Exception ex, Object possiblePos) {
        return new IVisitor.VisitorException(possiblePos instanceof IPos.IPosable ? ((IPos.IPosable)possiblePos).pos() : null,
            ex);
    }

    /** Utility function to print error messages in this printer's format */
    public String error(String message) {
        return "(error " + smtConfig.utils.quote(message) + ")";
    }

    @Override
    public Void visit(IResponse.IError e) throws IVisitor.VisitorException {
        append(error(e.errorMsg()));
        return null;
    }

    @Override
    public Void visit(IAssertionsResponse e) throws IVisitor.VisitorException {
        open();
        append(eol);
        for (IExpr n : e.assertions()) {
            n.accept(this);
            append(eol);
        }
        close();
        return null;
    }

    @Override
    public Void visit(IAssignmentResponse e) throws IVisitor.VisitorException {
        list(e.assignments(), p -> {
            open();
            p.first().accept(this);
            space();
            // SMT-LIB prints the value as true or false, which is how Java prints the Boolean second() always is
            atom(p.second().toString());
            close();
        });
        return null;
    }

    /** Prints the proof s-expression compactly; a proof that is a list of lists (e.g. cvc5's
     *  steps, z3's (set-logic) and (proof)) gets one element per line, as get-assertions does. */
    @Override
    public Void visit(IProofResponse e) throws IVisitor.VisitorException {
        ISexpr proof = e.proof();
        if (proof instanceof ISexpr.ISeq && !((ISexpr.ISeq)proof).sexprs().isEmpty()
                && ((ISexpr.ISeq)proof).sexprs().stream().allMatch(x -> x instanceof ISexpr.ISeq)) {
            open();
            append(eol);
            for (ISexpr x : ((ISexpr.ISeq)proof).sexprs()) {
                printList(x);
                append(eol);
            }
            close();
        } else {
            printList(proof);
        }
        return null;
    }

    /** Prints a list, "(a b)"; iterative,
     *  since solver output such as a proof can nest deeper than the Java stack allows (#132).
     *  Nested lists are printed here, not through visit(ISeq). */
    private void printList(ISexpr e) throws IVisitor.VisitorException {
        // Iterators, not indexes: a parsed list is a LinkedList
        java.util.ArrayDeque<java.util.Iterator<ISexpr>> open = new java.util.ArrayDeque<>();
        ISexpr next = e;
        while (true) {
            if (next instanceof ISexpr.ISeq) {
                open();
                java.util.Iterator<ISexpr> it = ((ISexpr.ISeq)next).sexprs().iterator();
                next = it.hasNext() ? it.next() : null;
                open.push(it);
                if (next != null) continue;
            } else {
                next.accept(this);
            }
            next = null;
            while (next == null && !open.isEmpty()) {
                if (open.peek().hasNext()) {
                    space();
                    next = open.peek().next();
                } else {
                    close();
                    open.pop();
                }
            }
            if (next == null) return;
        }
    }

    @Override
    public Void visit(IValueResponse e) throws IVisitor.VisitorException {
        list(e.values(), p -> {
            open();
            p.first().accept(this);
            space();
            p.second().accept(this);
            close();
        });
        return null;
    }

    @Override
    public Void visit(IUnsatCoreResponse e) throws IVisitor.VisitorException {
        list(e.names(), n -> n.accept(this));
        return null;
    }

    @Override
    public Void visit(IResponse.IUnsatAssumptionsResponse e) throws IVisitor.VisitorException {
        list(e.assumptions(), n -> n.accept(this));
        return null;
    }

    @Override
    public Void visit(IAttributeList e) throws IVisitor.VisitorException {
        list(e.attributes(), n -> n.accept(this));
        return null;
    }

    @Override
    public Void visit(ISexpr.IToken<?> e) throws IVisitor.VisitorException {
        Object v = e.value();
        // A generic token's raw value is meant to be printed as-is when that's already
        // safe (e.g. "hello" -- PrinterCoverageTest.sexprToken() depends on this staying
        // bare, unlike visit(IStringLiteral), which always quotes since a string literal
        // is never valid unquoted). Only a String value containing a character that would
        // break tokenization if left bare (whitespace, a parenthesis, an embedded double
        // quote, or a comment-starting ';') needs the same quoting visit(IStringLiteral)
        // uses, to remain valid, re-parseable SMT-LIB syntax.
        if (v instanceof String && needsStringQuoting((String) v)) {
            atom(smtConfig.utils.quote((String) v));
        } else {
            atom(String.valueOf(v));
        }
        return null;
    }

    private static boolean needsStringQuoting(String s) {
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (Character.isWhitespace(c) || c == '(' || c == ')' || c == '"' || c == ';') return true;
        }
        return false;
    }

    /** Prints one element of a list */
    @FunctionalInterface
    protected interface ElementPrinter<T> {
        /** Prints one element. */
        void print(T element) throws IVisitor.VisitorException;
    }

    /** Prints the elements as a list, "(a b c)": one space between elements, none inside the
     *  parentheses -- the spacing of every list this printer writes (#180) */
    protected <T> void list(Iterable<? extends T> elements, ElementPrinter<T> printer) throws IVisitor.VisitorException {
        open();
        boolean first = true;
        for (T element: elements) {
            if (!first) space();
            first = false;
            printer.print(element);
        }
        close();
    }

    /** Prints the elements of an array as a list; see {@link #list(Iterable, ElementPrinter)}. */
    protected <T> void list(T[] elements, ElementPrinter<T> printer) throws IVisitor.VisitorException {
        list(java.util.Arrays.asList(elements), printer);
    }

    @Override
    public Void visit(ISexpr.ISeq e) throws IVisitor.VisitorException {
        printList(e);
        return null;
    }

    @Override
    public Void visit(ISort.IDatatype e) throws VisitorException {
        if (e.symbols() != null) {
            open(); atom("par"); space();
            list(e.symbols(), x -> x.accept(this));
            space();
            list(e.constructors(), c -> c.accept(this));
            close();
        } else {
            list(e.constructors(), c -> c.accept(this));
        }
        return null;
    }
}
