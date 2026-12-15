/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.util.List;

import org.smtlib.IExpr.IAttribute;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.IPos.IPosable;
import org.smtlib.sexpr.ISexpr;

/** This interface represents responses that can be received from SMT-LIB commands. */
public interface IResponse extends INode {

    /** Returns true if the response is the success response or the empty response */
    boolean isOK();

    /** Returns true if the response is the success response */
    default boolean isSuccess() { return false; }

    /** Returns true if the response is the empty response, which prints as nothing */
    default boolean isEmpty() { return false; }

    /** Returns true if the response is an error response */
    //@ ensures \result <==> (this instanceof IResponse.IError);
    boolean isError();

    /** The interface for error responses */
    public static interface IError extends IResponse, IPosable {
        /** Returns the error message held by this response */
        String errorMsg();

        /** Returns the textual location for the response, if available and applicable, otherwise null. */
        /*@Nullable*/ IPos pos();
    }

    /** An interface for simple pairs of objects; used to represent value/assignment response items */
    public static interface IPair<T1,T2> {
        /** The first element. */
        T1 first();
        /** The second element. */
        T2 second();
    }


    /** The factory interface for creating the standard IResponse singleton and structured instances. */
    public static interface IFactory {
        /** An error response with the given message and no position. */
        IError error(String msg);
        /** An error response with the given position (may be null) and message. */
        IError error(/*@Nullable*//*@ReadOnly*/ IPos pos, String msg);
        /** The empty response, which prints as nothing. */
        IResponse empty();
        /** The {@code success} response. */
        IResponse success();
        /** The {@code unsupported} response. */
        IResponse unsupported();
        /** The {@code unknown} response. */
        IResponse unknown();
        /** The {@code sat} response. */
        IResponse sat();
        /** The {@code unsat} response. */
        IResponse unsat();
        /** The {@code immediate-exit} value (of {@code :error-behavior}). */
        IResponse immediate_exit();
        /** The {@code continued-execution} value (of {@code :error-behavior}). */
        IResponse continued_execution();
        /** The {@code memout} value (of {@code :reason-unknown}). */
        IResponse memout();
        /** The response when the solver's whole-run time limit (SMT.Configuration#timeoutTotal) ended it, normalized
         *  across solvers (z3 answers 'timeout' and exits; cvc5 reports the timeout on stderr and aborts); every later
         *  command to that solver gets the same response. Not standard SMT-LIB. */
        IResponse timeout();
        /** The {@code incomplete} value (of {@code :reason-unknown}). */
        IResponse incomplete();
        /** Returns a constant response with the given canonical name */
        ISymbol constant(String id);
        /** The argument has no SMT-LIB escapes and no enclosing quotes */
        IResponse stringLiteral(String value);
        /** A response holding the given non-negative numeral. */
        IResponse numericLiteral(int value);
        /** The response to get-option: the option's value. */
        IResponse get_option_response(IAttributeValue v);
        /** The response to get-info with a single attribute. */
        IResponse.IAttributeList get_info_response(IAttribute<?> attr);
        /** The response to get-info with a list of attributes. */
        IResponse.IAttributeList get_info_response(List<IAttribute<?>> attrList);
        /** The response to get-proof. */
        IResponse.IProofResponse get_proof_response(ISexpr proof);
        /** The response to get-value: (term, value) pairs. */
        IResponse.IValueResponse get_value_response(List<IPair<IExpr,IExpr>> values);
        /** A pair of the two given objects. */
        <T1,T2> IPair<T1,T2> pair(T1 first, T2 second);
        /** The response to get-assignment: (name, truth value) pairs. */
        IResponse.IAssignmentResponse get_assignment_response(List<IPair<IExpr.ISymbol,Boolean>> assignments);
        /** The response to get-unsat-assumptions. */
        IResponse.IUnsatAssumptionsResponse get_unsat_assumptions_response(List<IExpr> assumptions);
        /** The response to get-unsat-core: the names of the core's assertions. */
        IResponse.IUnsatCoreResponse get_unsat_core_response(List<ISymbol> names);
        /** The response to get-assertions. */
        IResponse.IAssertionsResponse get_assertions_response(List<IExpr> exprs);
    }

    /** Response type for get-info, carrying a list of attribute key-value pairs. */
    static public interface IAttributeList extends IResponse {
        /** The attributes, in order. */
        public List<IAttribute<? extends IAttributeValue>> attributes();
    }

    /** Response type for get-assignment, carrying a list of name-Boolean pairs. */
    static public interface IAssignmentResponse extends IResponse {
        /** The (name, truth value) pairs. */
        public List<IPair<IExpr.ISymbol,Boolean>> assignments();
    }

    /** Response type for get-value, carrying a list of expression-value pairs. */
    static public interface IValueResponse extends IResponse {
        /** The (term, value) pairs. */
        public List<IPair<IExpr,IExpr>> values();
    }

    /** Response type for get-unsat-core, carrying the names of the formulae in the unsat core. */
    static public interface IUnsatCoreResponse extends IResponse {
        /** The names of the assertions in the unsat core. */
        public List<IExpr.ISymbol> names();
    }

    /** Response type for get-unsat-assumptions, carrying the assumptions (terms, e.g. (not q)) in the unsat core. */
    static public interface IUnsatAssumptionsResponse extends IResponse {
        /** The assumptions in the unsat core. */
        public List<IExpr> assumptions();
    }

    /** Response type for get-assertions, carrying the list of currently asserted formulae. */
    static public interface IAssertionsResponse extends IResponse {
        /** The current assertions. */
        public List<IExpr> assertions();
    }

    /** Response type for get-proof. SMT-LIB leaves the proof format to the solver, so the
     *  proof is the solver's s-expression, uninterpreted. */
    static public interface IProofResponse extends IResponse {
        /** The proof, as the solver gave it. */
        public ISexpr proof();
    }
}
