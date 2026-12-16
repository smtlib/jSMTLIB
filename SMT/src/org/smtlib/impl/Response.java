/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.impl;


import java.util.LinkedList;
import java.util.List;

import org.smtlib.*;
import org.smtlib.IExpr.IAttribute;
import org.smtlib.IExpr.INumeral;
import org.smtlib.IExpr.IStringLiteral;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.IPos.IPosable;
import org.smtlib.IResponse.*;
import org.smtlib.sexpr.ISexpr;

/** This class holds subclasses that are implementations of the various IResponse interfaces.
 *  It is never itself instantiated -- only its nested classes and the constants below are used. */
public abstract class Response {
    /** Never instantiated -- this class exists only to hold the nested response
     *  implementation classes and the constants below. */
    private Response() {}

    final static String ERROR = "error";
    final static String OK = "success";
    /** The empty response, which prints as nothing. */
    final static public SMTExpr.Symbol EMPTY = new SMTExpr.Symbol("");
    /** The {@code success} response. */
    final static public SMTExpr.Symbol SUCCESS = new SMTExpr.Symbol(OK);
    /** The {@code unsupported} response. */
    final static public SMTExpr.Symbol UNSUPPORTED = new SMTExpr.Symbol("unsupported");
    /** The {@code unknown} response. */
    final static public SMTExpr.Symbol UNKNOWN = new SMTExpr.Symbol("unknown");
    /** The {@code sat} response. */
    final static public SMTExpr.Symbol SAT = new SMTExpr.Symbol("sat");
    /** The {@code unsat} response. */
    final static public SMTExpr.Symbol UNSAT = new SMTExpr.Symbol("unsat");
    /** The {@code immediate-exit} value of {@code :error-behavior}. */
    final static public SMTExpr.Symbol IMMEDIATE_EXIT = new SMTExpr.Symbol(Utils.IMMEDIATE_EXIT);
    /** The {@code continued-execution} value of {@code :error-behavior}. */
    final static public SMTExpr.Symbol CONTINUED_EXECUTION = new SMTExpr.Symbol(Utils.CONTINUED_EXECUTION);
    /** The {@code memout} value of {@code :reason-unknown}. */
    final static public SMTExpr.Symbol MEMOUT = new SMTExpr.Symbol(Utils.MEMOUT);
    /** The {@code timeout} response; see {@link IResponse.IFactory#timeout()}. */
    final static public SMTExpr.Symbol TIMEOUT = new SMTExpr.Symbol("timeout"); // not standard SMT-LIB: see IResponse.IFactory#timeout
    /** The {@code incomplete} value of {@code :reason-unknown}. */
    final static public SMTExpr.Symbol INCOMPLETE = new SMTExpr.Symbol(Utils.INCOMPLETE);

    /** Implements the IResponse.IPair interface */
    static public class Pair<T1,T2> implements IResponse.IPair<T1,T2>{
        /** Creates a pair of the given objects. */
        public Pair(T1 first, T2 second) { this.first = Require.nonNull(first, "the first element"); this.second = Require.nonNull(second, "the second element"); }
        /** The first element. */
        protected T1 first;
        /** The second element. */
        protected T2 second;
        @Override
        public T1 first() { return first; }
        @Override
        public T2 second() { return second; }
    }

    /** Implements the IResponse.IFactory interface */
    static public class Factory implements IResponse.IFactory {
        SMT.Configuration smtConfig;
        /** Creates a factory for the given configuration. */
        public Factory(SMT.Configuration smtConfig) { this.smtConfig = smtConfig; }

        @Override
        public IError error(String msg) { return new Error(msg); }

        @Override
        public IError error(/*@Nullable*//*@ReadOnly*/ IPos pos, String msg) { return new Error(pos,msg); }

        @Override
        public IResponse empty() { return EMPTY; }

        @Override
        public IResponse success() { return SUCCESS; }

        @Override
        public IResponse unsupported() { return UNSUPPORTED; }

        @Override
        public IResponse unknown() { return UNKNOWN; }

        @Override
        public IResponse sat() { return SAT; }

        @Override
        public IResponse unsat() { return UNSAT; }

        @Override
        public IResponse immediate_exit() { return IMMEDIATE_EXIT; }

        @Override
        public IResponse continued_execution() { return CONTINUED_EXECUTION; }

        @Override
        public IResponse memout() { return MEMOUT; }

        @Override
        public IResponse timeout() { return TIMEOUT; }

        @Override
        public IResponse incomplete() { return INCOMPLETE; }

        @Override
        public ISymbol constant(String sym) { return new SMTExpr.Symbol(sym); }

        @Override
        public IStringLiteral stringLiteral(String value) { return new SMTExpr.StringLiteral(smtConfig,value,false); }

        @Override
        public INumeral numericLiteral(int value) { return new SMTExpr.Numeral(value); }

        @Override
        public IResponse.IAttributeList get_info_response(IAttribute<? extends IAttributeValue> attr) {
            return new AttributeList(attr);
        }

        @Override
        public IResponse.IAttributeList get_info_response(List<IAttribute<? extends IAttributeValue>> attributes) {
            return new AttributeList(attributes);
        }

        @Override
        public <T1,T2> Pair<T1,T2> pair(T1 first, T2 second) {
            return new Pair<T1,T2>(first,second);
        }

        // The response to get-option is a literal or symbol or s-expression 
        @Override
        public IResponse get_option_response(IAttributeValue v) {
            return Require.nonNull(v, "the value");
        }

        @Override
        public ProofResponse get_proof_response(ISexpr proof) { return new ProofResponse(proof); }

        @Override
        public ValueResponse get_value_response(List<IPair<IExpr,IExpr>> values) {
            return new ValueResponse(values);
        }

        @Override
        public AssignmentResponse get_assignment_response(List<IResponse.IPair<IExpr.ISymbol,Boolean>> assignments) {
            return new AssignmentResponse(assignments);
        }

        @Override
        public UnsatAssumptionsResponse get_unsat_assumptions_response(List<IExpr> assumptions) {
            return new UnsatAssumptionsResponse(assumptions);
        }

        @Override
        public UnsatCoreResponse get_unsat_core_response(List<ISymbol> names) {
            return new UnsatCoreResponse(names);
        }

        @Override
        public AssertionsResponse get_assertions_response(List<IExpr> exprs) {
            return new AssertionsResponse(exprs);
        }

    }

    /** Implements the IResponse.IError interface */
    static public final class Error extends Pos.Printable implements IResponse.IError {

        private String msg;

        /** Creates an error response with no position. */
        public Error(String errorMsg) {
            this(null,errorMsg);
        }

        /** Creates an error response with the given position (may be null). */
        public Error(/*@Nullable*//*@ReadOnly*/ IPos pos, String errorMsg) {
            setPos(pos);
            this.msg = Require.nonNull(errorMsg, "the message");
        }

        @Override
        public boolean isOK() {
            return false;
        }

        @Override
        public boolean isError() {
            return true;
        }

        @Override
        public String errorMsg() {
            return msg;
        }

        /** Setting the textual position of the command */
        public <T extends IPosable> T setPos(T t, /*@Nullable*/ IPos p) { t.setPos(p); return t; }

        @Override
        public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Implements the IResponse.IAssignmentResponse interface */
    static public class AssignmentResponse extends Pos.Printable implements IResponse.IAssignmentResponse {
        private List<IPair<IExpr.ISymbol,Boolean>> assignments = new LinkedList<IPair<IExpr.ISymbol,Boolean>>();
        @Override
        public List<IPair<IExpr.ISymbol,Boolean>> assignments() { return assignments; }
        /** Creates a response holding the given assignments. */
        public AssignmentResponse(List<IPair<IExpr.ISymbol,Boolean>> assignments) {
            this.assignments = Require.elements(assignments, "the assignments");
        }

        @Override public boolean isOK() { return false; }
        @Override public boolean isError() { return false; }
        /** Appends an assignment. */
        public void add(IExpr.ISymbol name, Boolean value) {
            assignments.add(new Pair<IExpr.ISymbol,Boolean>(name,value));
        }

        @Override
        public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Implements the IResponse.IValueResponse interface */
    static public class ValueResponse extends Pos.Printable implements IResponse.IValueResponse {
        private List<IPair<IExpr,IExpr>> values = new LinkedList<IPair<IExpr,IExpr>>();
        @Override public List<IPair<IExpr,IExpr>> values() { return values; }
        /** Creates a response holding the given (term, value) pairs. */
        public ValueResponse(List<IPair<IExpr,IExpr>> values) {
            this.values = Require.elements(values, "the values");
            if (values.isEmpty()) throw new IllegalArgumentException("A get-value response must have at least one value");
        }

        @Override
        public boolean isOK() { return false; }
        @Override
        public boolean isError() { return false; }

        @Override
        public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Implements the IResponse.IAssertionsResponse interface */
    static public class AssertionsResponse extends Pos.Printable implements IResponse.IAssertionsResponse {
        private List<IExpr> assertions = new LinkedList<IExpr>();
        @Override public List<IExpr> assertions() { return assertions; }
        /** Creates a response holding the given assertions. */
        public AssertionsResponse(List<IExpr> assertions) {
            this.assertions = Require.elements(assertions, "the assertions");
        }

        @Override
        public boolean isOK() { return false; }
        @Override
        public boolean isError() { return false; }

        @Override
        public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Implements the IResponse.IUnsatAssumptionsResponse interface */
    static public class UnsatAssumptionsResponse extends Pos.Printable implements IResponse.IUnsatAssumptionsResponse {
        private List<IExpr> assumptions;
        @Override
        public List<IExpr> assumptions() { return assumptions; }

        /** Creates a response holding the given assumptions. */
        public UnsatAssumptionsResponse(List<IExpr> assumptions) {
            this.assumptions = Require.elements(assumptions, "the assumptions");
        }

        @Override
        public boolean isOK() { return false; }
        @Override
        public boolean isError() { return false; }

        @Override
        public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Implements the IResponse.IUnsatCoreResponse interface */
    static public class UnsatCoreResponse extends Pos.Printable implements IResponse.IUnsatCoreResponse {
        private List<ISymbol> names = new LinkedList<ISymbol>();
        @Override 
        public List<ISymbol> names() { return names; }

        /** Creates a response holding the given unsat-core names. */
        public UnsatCoreResponse(List<ISymbol> names) {
            this.names = Require.elements(names, "the names");
        }

        @Override
        public boolean isOK() { return false; }
        @Override
        public boolean isError() { return false; }

        @Override
        public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Implements the IResponse.IProofResponse interface */
    static public class ProofResponse extends Pos.Printable implements IResponse.IProofResponse {
        private final ISexpr proof;
        /** Creates a response holding the given proof. */
        public ProofResponse(ISexpr proof) { this.proof = Require.nonNull(proof, "the proof"); }
        @Override public ISexpr proof() { return proof; }
        @Override public boolean isOK() { return false; }
        @Override public boolean isError() { return false; }

        @Override
        public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }

    /** Implementation of IAttributeList: the attributes of a get-info response (named Seq before #162). */
    static public class AttributeList extends Pos.Printable implements IAttributeList {
        List<IAttribute<? extends IAttributeValue>> list = new LinkedList<IAttribute<? extends IAttributeValue>>();

        /** Creates a list holding a single attribute. */
        public <T extends IAttributeValue> AttributeList(IAttribute<T> attr) {
            list.add(Require.nonNull(attr, "the attribute"));
        }

        /** Creates a list holding the given attributes. */
        public AttributeList(List<IAttribute<? extends IAttributeValue>> list) {
            this.list = Require.elements(list, "the attributes");
            if (list.isEmpty()) throw new IllegalArgumentException("A get-info response must have at least one attribute");
        }

        @Override
        public List<IAttribute<? extends IAttributeValue>> attributes() { return list; }


        @Override
        public boolean isOK() {
            return false;
        }

        @Override
        public boolean isError() {
            return false;
        }

        @Override
        public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            return v.visit(this);
        }
    }


}
