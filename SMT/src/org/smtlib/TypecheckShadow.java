/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Proxy;
import java.util.ArrayList;
import java.util.List;
import java.util.function.Function;

import org.smtlib.ICommand.*;
import org.smtlib.IExpr.IKeyword;
import org.smtlib.solvers.Solver_test;

/** With --typecheck, a test solver run alongside a real one (#264). It is given each command that
 *  declares, defines, asserts or changes the assertion stack before the real solver is, and it checks
 *  the terms of get-value and check-sat-assuming. A command it rejects is not sent to the real solver:
 *  its error is the command's response. A command it accepts goes on, and its own response is dropped.
 *  It runs on a copy of the configuration, so it changes neither the output channels nor the run's
 *  settings; it follows the run's SMT-LIB version and :global-declarations. */
final class TypecheckShadow {

    private final SMT.Configuration config;
    private final SMT.Configuration shadowConfig;
    private final Solver_test shadow;

    /** A shadow for the solver if --typecheck is set and the solver is a real one, else null */
    static /*@Nullable*/ TypecheckShadow forSolver(SMT.Configuration config, /*@Nullable*/ ISolver solver) {
        return config.typecheck && solver != null && !(solver instanceof Solver_test)
                ? new TypecheckShadow(config) : null;
    }

    private TypecheckShadow(SMT.Configuration config) {
        this.config = config;
        try {
            shadowConfig = config.clone();
        } catch (CloneNotSupportedException e) {
            Utils.jacocoNeverExecuted(); // Configuration is Cloneable
            throw new IllegalStateException(e);
        }
        shadowConfig.verbose = 0;
        // of the --set-option options, only :global-declarations matters to type checking
        shadowConfig.setOptions = new ArrayList<>();
        shadowConfig.setOptionTexts = new ArrayList<>();
        for (int k = 0; k < config.setOptions.size(); k++) {
            if (isGlobalDeclarations(config.setOptions.get(k).option())) {
                shadowConfig.setOptions.add(config.setOptions.get(k));
                shadowConfig.setOptionTexts.add(config.setOptionTexts.get(k));
            }
        }
        shadow = new Solver_test(shadowConfig, null);
        shadow.start();
    }

    private static boolean isGlobalDeclarations(IKeyword key) {
        return Utils.GLOBAL_DECLARATIONS.equals(key.value());
    }

    /** The shadow's error for the command, or null if the real solver may have it */
    /*@Nullable*/ IResponse.IError check(ICommand cmd) {
        if (cmd instanceof Iget_value g) return terms(g.exprs());
        if (cmd instanceof Icheck_sat_assuming c) return literals(c.terms());
        if (cmd instanceof Iset_option so) {
            if (isGlobalDeclarations(so.option())) follow(s -> s.execute(cmd));
            return null;
        }
        if (cmd instanceof Iassert || cmd instanceof Ipush || cmd instanceof Ipop || cmd instanceof Iset_logic
                || cmd instanceof Ireset || cmd instanceof Ireset_assertions
                || cmd instanceof Ideclare_const || cmd instanceof Ideclare_fun || cmd instanceof Ideclare_sort
                || cmd instanceof Ideclare_sort_parameter || cmd instanceof Ideclare_datatype
                || cmd instanceof Ideclare_datatypes || cmd instanceof Idefine_const || cmd instanceof Idefine_fun
                || cmd instanceof Idefine_funs_rec || cmd instanceof Idefine_sort) {
            return gate(s -> s.execute(cmd));
        }
        return null;
    }

    /** Runs the operation on the shadow; returns its error, or null */
    /*@Nullable*/ IResponse.IError gate(Function<ISolver,IResponse> op) {
        shadowConfig.smtlib = config.smtlib;
        IResponse r = op.apply(shadow);
        return r instanceof IResponse.IError e ? e : null;
    }

    /** Runs the operation on the shadow, whatever its response */
    void follow(Function<ISolver,IResponse> op) {
        gate(op);
    }

    /** The first sort error among get-value's terms, or null */
    /*@Nullable*/ IResponse.IError terms(List<IExpr> terms) {
        shadowConfig.smtlib = config.smtlib;
        for (IExpr t: terms) {
            List<IResponse> errs = TypeChecker.checkTerm(shadow.symbolTable(), t);
            if (!errs.isEmpty()) return (IResponse.IError) errs.get(0);
        }
        return null;
    }

    /** The first sort error among check-sat-assuming's literals, or null */
    /*@Nullable*/ IResponse.IError literals(List<IExpr> literals) {
        shadowConfig.smtlib = config.smtlib;
        for (IExpr e: literals) {
            List<IResponse> errs = TypeChecker.check(shadow.symbolTable(), e);
            if (!errs.isEmpty()) return (IResponse.IError) errs.get(0);
        }
        return null;
    }

    /** The solver as a script sees it: each command it executes is checked first (IScript.execute) */
    ISolver gating(ISolver solver) {
        return (ISolver) Proxy.newProxyInstance(ISolver.class.getClassLoader(), new Class<?>[] { ISolver.class },
            (proxy, method, args) -> {
                if (method.getName().equals("execute") && args != null && args.length == 1 && args[0] instanceof ICommand c) {
                    IResponse.IError refused = check(c);
                    if (refused != null) return refused;
                }
                try {
                    return method.invoke(solver, args);
                } catch (InvocationTargetException e) {
                    throw e.getCause();
                }
            });
    }
}
