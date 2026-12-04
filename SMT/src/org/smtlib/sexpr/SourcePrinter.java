/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.sexpr;

import java.io.StringWriter;
import java.io.Writer;
import java.util.List;

import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.ILogic;
import org.smtlib.INode;
import org.smtlib.IPos;
import org.smtlib.IResponse;
import org.smtlib.ISort;
import org.smtlib.ITheory;
import org.smtlib.IVisitor;
import org.smtlib.SMT;

/**
 * Prints a parsed tree as its source text (#92). A node with sourceElements (see
 * SMT.Configuration.sourceTokens) prints its own tokens, each with its leading white space and
 * comments, and its child nodes, in source order; a leaf token prints its source text; any other
 * node (e.g. one built in code) prints as Printer prints it, with its children printed by this
 * printer. A token's leading white space and comments are printed only when the output before it
 * is source text, so a parsed node inside a node built in code is printed without them.
 * Printer itself never prints source text, so the solver translators that extend it cannot.
 */
public class SourcePrinter extends Printer {

    /** Whether the output so far ends with source text */
    private boolean afterSource;

    /** Creates a printer writing to w; if leadingTrivia, the first token printed has its leading
     *  white space and comments */
    public SourcePrinter(SMT.Configuration smtConfig, Writer w, boolean leadingTrivia) {
        super(smtConfig, w);
        afterSource = leadingTrivia;
    }

    /** Creates a printer writing to w that omits the leading white space and comments of the first token */
    public SourcePrinter(SMT.Configuration smtConfig, Writer w) {
        this(smtConfig, w, false);
    }

    @Override
    public SourcePrinter newPrinter(Writer w) {
        return new SourcePrinter(smtConfig, w);
    }

    @Override
    public <T extends INode> String toString(T expr) {
        return write(smtConfig, expr);
    }

    /** The source text of the node, without its leading white space and comments */
    static public <T extends INode> String write(SMT.Configuration smtConfig, T e) {
        try {
            StringWriter w = new StringWriter();
            e.accept(new SourcePrinter(smtConfig, w));
            return w.toString();
        } catch (IVisitor.VisitorException ex) {
            return "<<ERROR: " + ex.getMessage() + ">>";
        }
    }

    @Override
    protected void append(String s) throws IVisitor.VisitorException {
        super.append(s);
        afterSource = false;
    }

    /** Prints a token's source text, preceded by its leading trivia if the output ends with source text */
    public void printToken(ILexToken t) throws IVisitor.VisitorException {
        String text = t.sourceText();
        if (text == null) throw new IVisitor.VisitorException(t.pos(), "A token without source: " + t);
        if (afterSource) super.append(t.leadingTrivia());
        super.append(text);
        afterSource = true;
    }

    /** Prints e from its source if it is a token with a source or has sourceElements; returns whether it did */
    protected boolean printSource(Object e) throws IVisitor.VisitorException {
        if (e instanceof ILexToken t) {
            IPos p = t.pos();
            if (p == null || p.source() == null) return false;
            printToken(t);
            return true;
        }
        if (!(e instanceof IPos.IPosable n)) return false;
        List<Object> elements = n.sourceElements();
        if (elements == null) return false;
        for (Object o : elements) {
            if (o instanceof ILexToken t) printToken(t);
            else ((INode)o).accept(this);
        }
        return true;
    }

    // Every visit method of Printer is overridden (checked by a test), so that every node, at any
    // depth, is printed from its source when it can be

    @Override
    public Void visit(ICommand e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iassert e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Icheck_sat e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Icheck_sat_assuming e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Icomment e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ideclare_const e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ideclare_datatype e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ideclare_datatypes e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ideclare_fun e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ideclare_sort e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ideclare_sort_parameter e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Idefine_const e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Idefine_fun e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Idefine_fun_rec e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Idefine_funs_rec e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Idefine_sort e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iecho e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iexit e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iget_assertions e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iget_assignment e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iget_info e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iget_model e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iget_option e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iget_proof e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iget_unsat_assumptions e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iget_unsat_core e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iget_value e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ipop e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ipush e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ireset e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ireset_assertions e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.IScript e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iset_info e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iset_logic e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ICommand.Iset_option e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IAsIdentifier e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IAttribute<? extends org.smtlib.IAttributeValue> e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IAttributedExpr e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IBinaryLiteral e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IBinding e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IConstructor e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IDecimal e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IDeclaration e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IError e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IExists e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IFcnExpr e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IForall e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IFunctionDeclaration e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IHexLiteral e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IKeyword e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.ILambda e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.ILet e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IMatch e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IMatchCase e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.INumeral e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IParameterizedIdentifier e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IPattern e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IPatternTerms e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.ISelector e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.ISortDeclaration e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.IStringLiteral e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IExpr.ISymbol e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ILogic e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IResponse e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IResponse.IAssertionsResponse e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IResponse.IAssignmentResponse e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IResponse.IAttributeList e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IResponse.IError e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IResponse.IProofResponse e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IResponse.IUnsatAssumptionsResponse e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IResponse.IUnsatCoreResponse e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(IResponse.IValueResponse e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ISort.IAbbreviation e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ISort.IApplication e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ISort.IDatatype e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ISort.IFamily e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ISort.IFcnSort e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ISort.IParameter e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ITheory e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ISexpr.ISeq e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }

    @Override
    public Void visit(ISexpr.IToken<?> e) throws IVisitor.VisitorException {
        return printSource(e) ? null : super.visit(e);
    }
}
