/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;


import org.smtlib.ICommand.IScript;
import org.smtlib.IExpr.*;
import org.smtlib.IExpr.IError;
import org.smtlib.IResponse.*;
import org.smtlib.ISort.*;
import org.smtlib.sexpr.ISexpr;

/** This is a visitor interface for visitors over IExpr ASTs. Each AST class implements
 * an accept method that calls the appropriate element of the IVisitor class. An implementation
 * of the IVisitor class will implement an appropriate action in the visit() method.
 * The type parameter T is the return type of the visit method.
 */
public interface IVisitor</*@Nullable*/T extends /*@Nullable*/ Object> {
    /** Visits an attribute. */
    public /*@Nullable*/T visit(IAttribute<?> e) throws VisitorException;
    //public /*@Nullable*/T visit(IAttributeValue e) throws VisitorException;
    /** Visits an attributed expression {@code (! e attr...)}. */
    public /*@Nullable*/T visit(IAttributedExpr e) throws VisitorException;
    /** Visits the value of a programmatically built {@code :pattern} attribute; by default does nothing. */
    default public /*@Nullable*/T visit(IPatternTerms e) throws VisitorException { return null; }
    /** Visits a binary literal. */
    public /*@Nullable*/T visit(IBinaryLiteral e) throws VisitorException;
    /** Visits a let binding. */
    public /*@Nullable*/T visit(IBinding e) throws VisitorException;
    /** Visits a decimal literal. */
    public /*@Nullable*/T visit(IDecimal e) throws VisitorException;
    /** Visits an error node. */
    public /*@Nullable*/T visit(IError e) throws VisitorException;
    /** Visits an exists expression. */
    public /*@Nullable*/T visit(IExists e) throws VisitorException;
    /** Visits a function application. */
    public /*@Nullable*/T visit(IFcnExpr e) throws VisitorException;
    /** Visits a forall expression. */
    public /*@Nullable*/T visit(IForall e) throws VisitorException;
    /** Visits a hexadecimal literal. */
    public /*@Nullable*/T visit(IHexLiteral e) throws VisitorException;
    //public /*@Nullable*/T visit(IIdentifier e) throws VisitorException;
    /** Visits a keyword. */
    public /*@Nullable*/T visit(IKeyword e) throws VisitorException;
    /** Visits a lambda expression. */
    public /*@Nullable*/T visit(ILambda e) throws VisitorException;
    /** Visits a let expression. */
    public /*@Nullable*/T visit(ILet e) throws VisitorException;
    //public /*@Nullable*/T visit(ILiteral e) throws VisitorException;
    /** Visits a numeral. */
    public /*@Nullable*/T visit(INumeral e) throws VisitorException;
    /** Visits a datatype body. */
    public /*@Nullable*/T visit(ISort.IDatatype e) throws VisitorException;
    /** Visits a datatype's sort declaration (name and arity). */
    public /*@Nullable*/T visit(IExpr.ISortDeclaration e) throws VisitorException;
    /** Visits a datatype selector. */
    public /*@Nullable*/T visit(ISelector e) throws VisitorException;
    /** Visits a datatype constructor. */
    public /*@Nullable*/T visit(IConstructor e) throws VisitorException;
    /** Visits a sorted variable declaration. */
    public /*@Nullable*/T visit(IDeclaration e) throws VisitorException;
    /** Visits a function declaration of define-funs-rec. */
    public /*@Nullable*/T visit(IFunctionDeclaration e) throws VisitorException;
    /** Visits an indexed identifier {@code (_ f i...)}. */
    public /*@Nullable*/T visit(IParameterizedIdentifier e) throws VisitorException;
    /** Visits a sort-qualified identifier {@code (as f s)}. */
    public /*@Nullable*/T visit(IAsIdentifier e) throws VisitorException;
    /** Visits a string literal. */
    public /*@Nullable*/T visit(IStringLiteral e) throws VisitorException;
    /** Visits a symbol. */
    public /*@Nullable*/T visit(ISymbol e) throws VisitorException;
    /** Visits a script. */
    public /*@Nullable*/T visit(IScript e) throws VisitorException;
    /** Visits a command; the default for every command kind. */
    public /*@Nullable*/T visit(ICommand e) throws VisitorException;
    // Specific visit methods for ICommand subtypes; by default delegate to visit(ICommand e)
    // so that existing IVisitor implementations need not be updated.
    /** Visits an assert command. */
    default public /*@Nullable*/T visit(ICommand.Iassert e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a check-sat command. */
    default public /*@Nullable*/T visit(ICommand.Icheck_sat e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a check-sat-assuming command. */
    default public /*@Nullable*/T visit(ICommand.Icheck_sat_assuming e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a declare-const command. */
    default public /*@Nullable*/T visit(ICommand.Ideclare_const e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a declare-datatype command. */
    default public /*@Nullable*/T visit(ICommand.Ideclare_datatype e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a declare-datatypes command. */
    default public /*@Nullable*/T visit(ICommand.Ideclare_datatypes e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a declare-fun command. */
    default public /*@Nullable*/T visit(ICommand.Ideclare_fun e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a declare-sort command. */
    default public /*@Nullable*/T visit(ICommand.Ideclare_sort e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a declare-sort-parameter command. */
    default public /*@Nullable*/T visit(ICommand.Ideclare_sort_parameter e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a define-const command. */
    default public /*@Nullable*/T visit(ICommand.Idefine_const e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a define-fun command. */
    default public /*@Nullable*/T visit(ICommand.Idefine_fun e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a define-fun-rec command. */
    default public /*@Nullable*/T visit(ICommand.Idefine_fun_rec e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a define-funs-rec command. */
    default public /*@Nullable*/T visit(ICommand.Idefine_funs_rec e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a define-sort command. */
    default public /*@Nullable*/T visit(ICommand.Idefine_sort e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits an echo command. */
    default public /*@Nullable*/T visit(ICommand.Iecho e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a comment. */
    default public /*@Nullable*/T visit(ICommand.Icomment e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits an exit command. */
    default public /*@Nullable*/T visit(ICommand.Iexit e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a get-assertions command. */
    default public /*@Nullable*/T visit(ICommand.Iget_assertions e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a get-assignment command. */
    default public /*@Nullable*/T visit(ICommand.Iget_assignment e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a get-info command. */
    default public /*@Nullable*/T visit(ICommand.Iget_info e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a get-model command. */
    default public /*@Nullable*/T visit(ICommand.Iget_model e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a get-option command. */
    default public /*@Nullable*/T visit(ICommand.Iget_option e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a get-proof command. */
    default public /*@Nullable*/T visit(ICommand.Iget_proof e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a get-unsat-assumptions command. */
    default public /*@Nullable*/T visit(ICommand.Iget_unsat_assumptions e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a get-unsat-core command. */
    default public /*@Nullable*/T visit(ICommand.Iget_unsat_core e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a get-value command. */
    default public /*@Nullable*/T visit(ICommand.Iget_value e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a pop command. */
    default public /*@Nullable*/T visit(ICommand.Ipop e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a push command. */
    default public /*@Nullable*/T visit(ICommand.Ipush e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a reset command. */
    default public /*@Nullable*/T visit(ICommand.Ireset e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a reset-assertions command. */
    default public /*@Nullable*/T visit(ICommand.Ireset_assertions e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a set-info command. */
    default public /*@Nullable*/T visit(ICommand.Iset_info e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a set-logic command. */
    default public /*@Nullable*/T visit(ICommand.Iset_logic e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a set-option command. */
    default public /*@Nullable*/T visit(ICommand.Iset_option e) throws VisitorException {
        return visit((ICommand)e);
    }
    /** Visits a match expression. */
    public /*@Nullable*/T visit(IExpr.IMatch e) throws VisitorException;
    /** Visits a match case. */
    public /*@Nullable*/T visit(IExpr.IMatchCase e) throws VisitorException;
    /** Visits a match pattern. */
    public /*@Nullable*/T visit(IExpr.IPattern e) throws VisitorException;

    /** Visits a sort family. */
    public /*@Nullable*/T visit(ISort.IFamily s) throws VisitorException;
    /** Visits a sort abbreviation. */
    public /*@Nullable*/T visit(ISort.IAbbreviation s) throws VisitorException;
    /** Visits a sort application. */
    public /*@Nullable*/T visit(ISort.IApplication s) throws VisitorException;
    /** Visits a function sort. */
    public /*@Nullable*/T visit(ISort.IFcnSort s) throws VisitorException;
    /** Visits a sort parameter. */
    public /*@Nullable*/T visit(ISort.IParameter s) throws VisitorException;

    /** Visits a logic definition. */
    public /*@Nullable*/T visit(ILogic s) throws VisitorException;
    /** Visits a theory definition. */
    public /*@Nullable*/T visit(ITheory s) throws VisitorException;

    /** Visits a response. */
    public /*@Nullable*/T visit(IResponse e) throws VisitorException;
    /** Visits an error response. */
    public /*@Nullable*/T visit(IResponse.IError e) throws VisitorException;
    /** Visits a get-assertions response. */
    public /*@Nullable*/T visit(IResponse.IAssertionsResponse e) throws VisitorException;
    /** Visits a get-assignment response. */
    public /*@Nullable*/T visit(IResponse.IAssignmentResponse e) throws VisitorException;
    /** Visits a get-proof response. */
    public /*@Nullable*/T visit(IResponse.IProofResponse e) throws VisitorException;
    /** Visits a get-value response. */
    public /*@Nullable*/T visit(IResponse.IValueResponse e) throws VisitorException;
    /** Visits a get-unsat-core response. */
    public /*@Nullable*/T visit(IResponse.IUnsatCoreResponse e) throws VisitorException;
    /** Visits a get-unsat-assumptions response. */
    public /*@Nullable*/T visit(IResponse.IUnsatAssumptionsResponse e) throws VisitorException;
    /** Visits a get-info response. */
    public /*@Nullable*/T visit(IResponse.IAttributeList e) throws VisitorException;

    /** Visits a sequence s-expression; its tokens are visited as the typed nodes they are. */
    public /*@Nullable*/T visit(ISexpr.ISeq e) throws VisitorException;

    /** The exception for a visitor reaching node where it should not: an internal error, at node's position */
    public static VisitorException internalError(Object node, String what) {
        IPos pos = node instanceof IPos.IPosable p ? p.pos() : null;
        return new VisitorException(pos, "INTERNAL ERROR: " + what);
    }

    /** A visitor of expressions only: visiting anything that is not part of an expression (a command, sort,
     *  response, ...) is an internal error, reported as a VisitorException. A visitor that visits sorts
     *  overrides those methods.
     * @param <T> the type of the return value
     */
    public interface IExprVisitor</*@Nullable*/T extends /*@Nullable*/ Object> extends IVisitor<T> {
        @Override default public /*@Nullable*/T visit(IAttribute<?> e) throws VisitorException {
            throw internalError(e, "an attribute is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IScript e) throws VisitorException {
            throw internalError(e, "a script is not an expression");
        }
        @Override default public /*@Nullable*/T visit(ICommand e) throws VisitorException {
            throw internalError(e, "a command is not an expression");
        }
        @Override default public /*@Nullable*/T visit(ISort.IFamily e) throws VisitorException {
            throw internalError(e, "a sort is not an expression");
        }
        @Override default public /*@Nullable*/T visit(ISort.IAbbreviation e) throws VisitorException {
            throw internalError(e, "a sort is not an expression");
        }
        @Override default public /*@Nullable*/T visit(ISort.IApplication e) throws VisitorException {
            throw internalError(e, "a sort is not an expression");
        }
        @Override default public /*@Nullable*/T visit(ISort.IFcnSort e) throws VisitorException {
            throw internalError(e, "a sort is not an expression");
        }
        @Override default public /*@Nullable*/T visit(ISort.IParameter e) throws VisitorException {
            throw internalError(e, "a sort is not an expression");
        }
        @Override default public /*@Nullable*/T visit(ILogic e) throws VisitorException {
            throw internalError(e, "a logic is not an expression");
        }
        @Override default public /*@Nullable*/T visit(ITheory e) throws VisitorException {
            throw internalError(e, "a theory is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IResponse e) throws VisitorException {
            throw internalError(e, "a response is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IResponse.IError e) throws VisitorException {
            throw internalError(e, "a response is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IResponse.IAssertionsResponse e) throws VisitorException {
            throw internalError(e, "a response is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IResponse.IAssignmentResponse e) throws VisitorException {
            throw internalError(e, "a response is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IResponse.IProofResponse e) throws VisitorException {
            throw internalError(e, "a response is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IResponse.IValueResponse e) throws VisitorException {
            throw internalError(e, "a response is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IResponse.IUnsatCoreResponse e) throws VisitorException {
            throw internalError(e, "a response is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IResponse.IUnsatAssumptionsResponse e) throws VisitorException {
            throw internalError(e, "a response is not an expression");
        }
        @Override default public /*@Nullable*/T visit(IResponse.IAttributeList e) throws VisitorException {
            throw internalError(e, "a response is not an expression");
        }
        @Override default public /*@Nullable*/T visit(ISexpr.ISeq e) throws VisitorException {
            throw internalError(e, "an s-expression is not an expression");
        }
    }

    /** This class is an implementation of IVisitor meant for further derivation:
     * each visitor is implemented to visit its children without doing anything else;
     * the default return value is null.
     * @param <T> the type of the return value
     */
    public class TreeVisitor</*@Nullable*/T> implements IVisitor</*@Nullable*/T> {

        /** Creates a visitor that walks the whole tree */
        public TreeVisitor() {}

        @Override
        public /*@Nullable*/T visit(IAttribute<?> e) throws VisitorException {
            e.keyword().accept(this);
            if (e.attrValue() instanceof INode) {
                ((INode)e.attrValue()).accept(this);
            }
            return null;
        }

//        @Override
//        public /*@Nullable*/T visit(IAttributeValue e) throws VisitorException {
//            return null;
//        }

        @Override
        public /*@Nullable*/T visit(IAttributedExpr e) throws VisitorException {
            e.expr().accept(this);
            for (IAttribute<?> a: e.attributes()) a.accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IPatternTerms e) throws VisitorException {
            for (IExpr t: e.terms()) t.accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IBinaryLiteral e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IBinding e) throws VisitorException {
            e.parameter().accept(this);
            e.expr().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IDecimal e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IError e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(org.smtlib.IResponse.IError e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IExists e) throws VisitorException {
            for (IDeclaration d: e.parameters()) d.accept(this);
            e.expr().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IFcnExpr e) throws VisitorException {
            e.head().accept(this);
            for (IExpr p: e.args()) p.accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IForall e) throws VisitorException {
            for (IDeclaration d: e.parameters()) d.accept(this);
            e.expr().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(ILambda e) throws VisitorException {
            for (IDeclaration d: e.parameters()) d.accept(this);
            e.expr().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IHexLiteral e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IKeyword e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(ILet e) throws VisitorException {
            for (IBinding d: e.bindings()) d.accept(this);
            e.expr().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(INumeral e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IDeclaration e) throws VisitorException {
            e.parameter().accept(this);
            e.sort().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IExpr.IFunctionDeclaration e) throws VisitorException {
            e.symbol().accept(this);
            for (IDeclaration d : e.parameters()) d.accept(this);
            e.sort().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IExpr.ISelector e) throws VisitorException {
            e.symbol().accept(this);
            e.sort().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IExpr.IConstructor e) throws VisitorException {
            e.symbol().accept(this);
            for (IExpr.ISelector s : e.selectors()) s.accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IParameterizedIdentifier e) throws VisitorException {
            e.head().accept(this);
            for (IExpr.IIndex idx: e.indices()) idx.accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IAsIdentifier e) throws VisitorException {
            e.head().accept(this);
            e.qualifier().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IStringLiteral e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(ISymbol e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IScript e) throws VisitorException {
            for (ICommand c: e.commands()) c.accept(this);
            return null;
        }

        // This should be implemented by each command, so this could be abstract
        // For now at least, we implement it here to avoid the nuisance of
        // requiring implementations when it is not needed
        @Override
        public /*@Nullable*/T visit(ICommand e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(ICommand.Iassert e) throws VisitorException {
            e.expr().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Icheck_sat e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Icheck_sat_assuming e) throws VisitorException {
            for (IExpr x : e.terms()) x.accept(this);
            return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Ideclare_const e) throws VisitorException {
            e.symbol().accept(this); e.resultSort().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Ideclare_datatype e) throws VisitorException {
            e.sortDeclaration().accept(this); e.datatype().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Ideclare_datatypes e) throws VisitorException {
            for (IExpr.ISortDeclaration sd : e.sortDeclarations()) sd.accept(this);
            for (ISort.IDatatype dt : e.datatypes()) dt.accept(this);
            return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Ideclare_fun e) throws VisitorException {
            e.symbol().accept(this);
            for (ISort s : e.argSorts()) s.accept(this);
            e.resultSort().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Ideclare_sort e) throws VisitorException {
            e.sortSymbol().accept(this); e.arity().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Ideclare_sort_parameter e) throws VisitorException {
            e.sortSymbol().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Idefine_const e) throws VisitorException {
            e.symbol().accept(this); e.resultSort().accept(this); e.expression().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Idefine_fun e) throws VisitorException {
            e.symbol().accept(this);
            for (IDeclaration d : e.parameters()) d.accept(this);
            e.resultSort().accept(this); e.expression().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Idefine_fun_rec e) throws VisitorException {
            e.symbol().accept(this);
            for (IDeclaration d : e.parameters()) d.accept(this);
            e.resultSort().accept(this); e.expression().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Idefine_funs_rec e) throws VisitorException {
            for (IExpr.IFunctionDeclaration d : e.declarations()) d.accept(this);
            for (IExpr body : e.bodies()) body.accept(this);
            return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Idefine_sort e) throws VisitorException {
            e.sortSymbol().accept(this);
            for (IParameter p : e.parameters()) p.accept(this);
            e.expression().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Iecho e) throws VisitorException {
            e.arg().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Icomment e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Iexit e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Iget_assertions e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Iget_assignment e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Iget_info e) throws VisitorException {
            e.infoflag().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Iget_model e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Iget_option e) throws VisitorException {
            e.option().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Iget_proof e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Iget_unsat_assumptions e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Iget_unsat_core e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Iget_value e) throws VisitorException {
            for (IExpr x : e.exprs()) x.accept(this);
            return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Ipop e) throws VisitorException {
            e.number().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Ipush e) throws VisitorException {
            e.number().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Ireset e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Ireset_assertions e) throws VisitorException { return null; }
        @Override
        public /*@Nullable*/T visit(ICommand.Iset_info e) throws VisitorException {
            e.infoflag().accept(this);
            if (e.value() instanceof INode) ((INode)e.value()).accept(this);
            return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Iset_logic e) throws VisitorException {
            e.logic().accept(this); return null;
        }
        @Override
        public /*@Nullable*/T visit(ICommand.Iset_option e) throws VisitorException {
            e.option().accept(this);
            if (e.value() instanceof INode) ((INode)e.value()).accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IResponse e) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IFamily s) throws VisitorException {
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IAbbreviation s) throws VisitorException {
            s.identifier().accept(this);
            for (IParameter p: s.parameters()) p.accept(this);
            s.sortExpression().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IApplication s) throws VisitorException {
            s.family().accept(this);
            for (ISort ss: s.parameters()) ss.accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IFcnSort s) throws VisitorException {
            for (ISort ss: s.argSorts()) ss.accept(this);
            s.resultSort().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IParameter s) throws VisitorException {
            s.symbol().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(ILogic s) throws VisitorException {
            s.logicName().accept(this);
            for (IAttribute<?> attr: s.attributeList()) {
                attr.accept(this);
            }
            return null;
        }

        @Override
        public /*@Nullable*/T visit(ITheory s) throws VisitorException {
            s.theoryName().accept(this);
            for (IAttribute<?> attr: s.attributeList()) {
                attr.accept(this);
            }
            return null;
        }

        @Override
        public T visit(IAssertionsResponse e) throws VisitorException {
            for (IExpr t : e.assertions()) {
                t.accept(this);
            }
            return null;
        }

        @Override
        public T visit(IAssignmentResponse e) throws VisitorException {
            for (IResponse.IPair<ISymbol,Boolean> p : e.assignments()) {
                p.first().accept(this);
            }
            return null;
        }

        @Override
        public T visit(IProofResponse e) throws VisitorException {
            e.proof().accept(this);
            return null;
        }

        @Override
        public T visit(IValueResponse e) throws VisitorException {
            for (IResponse.IPair<IExpr,IExpr> p : e.values()) {
                p.first().accept(this);
                p.second().accept(this);
            }
            return null;
        }

        @Override
        public T visit(IUnsatCoreResponse e) throws VisitorException {
            for (ISymbol s: e.names()) {
                s.accept(this);
            }
            return null;
        }

        @Override
        public T visit(IResponse.IUnsatAssumptionsResponse e) throws VisitorException {
            for (IExpr s: e.assumptions()) {
                s.accept(this);
            }
            return null;
        }

        @Override
        public T visit(IAttributeList e) throws VisitorException {
            for (IAttribute<?> a : e.attributes()) {
                a.accept(this);
            }
            return null;
        }

        /** Iterative, since a list (e.g. a proof) can nest deeper than the Java stack allows
         *  (#132); nested lists are walked here, not through visit(ISeq). */
        @Override
        public T visit(ISexpr.ISeq e) throws VisitorException {
            java.util.ArrayDeque<java.util.Iterator<ISexpr>> open = new java.util.ArrayDeque<>();
            open.push(e.sexprs().iterator());
            while (!open.isEmpty()) {
                if (!open.peek().hasNext()) {
                    open.pop();
                    continue;
                }
                ISexpr x = open.peek().next();
                if (x instanceof ISexpr.ISeq) open.push(((ISexpr.ISeq)x).sexprs().iterator());
                else x.accept(this);
            }
            return null;
        }

        @Override
        public T visit(ISort.IDatatype e) throws VisitorException {
            if (e.symbols() != null) for (IExpr.ISymbol s : e.symbols()) s.accept(this);
            for (IExpr.IConstructor c : e.constructors()) c.accept(this);
            return null;
        }

        @Override
        public T visit(IExpr.ISortDeclaration e) throws VisitorException {
            e.symbol().accept(this);
            e.arity().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IExpr.IMatch e) throws VisitorException {
            e.expr().accept(this);
            for (IExpr.IMatchCase mc : e.cases()) mc.accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IExpr.IMatchCase e) throws VisitorException {
            e.pattern().accept(this);
            e.body().accept(this);
            return null;
        }

        @Override
        public /*@Nullable*/T visit(IExpr.IPattern e) throws VisitorException {
            e.constructor().accept(this);
            for (IExpr.ISymbol v : e.params()) v.accept(this);
            return null;
        }

    }

    /** An Exception class to use if there is a problem during execution of an
     * IVisitor (e.g. in printing or translating formulae). 
     * @author David R. Cok
     */
    public static class VisitorException extends Exception implements IPos.IPosable {
        private static final long serialVersionUID = 1L;
        /** Position information about the textual location of the error */
        @SuppressWarnings("serial") /*@Nullable*/ /*@ReadOnly*/ public IPos pos;

        @Override
        public /*@Nullable*/ /*@ReadOnly*/IPos pos() { return pos; }

        @Override
        public void setPos(/*@Nullable*/ /*@ReadOnly*/IPos pos) { this.pos = pos; }

        /** Constructor for an exception */
        public VisitorException(/*@Nullable*//*@ReadOnly*/IPos pos, String msg) { 
            super(msg); 
            this.pos = pos; 
        }

        /** Constructor taking an exception */
        public VisitorException(Throwable e) {
            super(e);
            this.pos = null;
        }

        /** Constructor taking an exception */
        public VisitorException(/*@Nullable*/IPos pos, Throwable e) {
            super(e);
            this.pos = pos;
        }
    }

}
