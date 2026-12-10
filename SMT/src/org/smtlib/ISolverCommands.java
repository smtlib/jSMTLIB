/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import org.smtlib.ICommand.*;
import org.smtlib.IExpr.IKeyword;
import org.smtlib.IExpr.IStringLiteral;

/** The SMT-LIB commands of {@link ISolver}, without its lifecycle ({@code start}, {@code exit},
 *  {@code forceExit}, {@code smt()}); {@link SolverHandle} offers them to clients (#260).
 *  Each method has the meaning of the {@link ISolver} method of the same name. */
public interface ISolverCommands {

    IResponse reset();
    IResponse reset_assertions();
    IResponse echo(IStringLiteral arg);
    void comment(String comment);
    IResponse set_logic(/*@Nullable*/ IPos pos, String logicName);
    IResponse push(int number);
    IResponse pop(int number);
    IResponse assertExpr(IExpr expr);
    IResponse check_sat();
    IResponse check_sat_assuming(IExpr... exprs);
    IResponse declare_const(Ideclare_const cmd);
    IResponse declare_datatype(Ideclare_datatype cmd);
    IResponse declare_datatypes(Ideclare_datatypes cmd);
    IResponse declare_fun(Ideclare_fun cmd);
    IResponse declare_sort(Ideclare_sort cmd);
    IResponse declare_sort_parameter(Ideclare_sort_parameter cmd);
    IResponse define_const(Idefine_const cmd);
    IResponse define_fun(Idefine_fun cmd);
    IResponse define_fun_rec(Idefine_fun_rec cmd);
    IResponse define_funs_rec(Idefine_funs_rec cmd);
    IResponse define_sort(Idefine_sort cmd);
    IResponse set_option(IKeyword option, IAttributeValue value);
    IResponse set_info(IKeyword key, IAttributeValue value);
    IResponse get_assertions();
    IResponse get_proof();
    IResponse get_model();
    IResponse get_unsat_assumptions();
    IResponse get_unsat_core();
    IResponse get_value(IExpr... terms);
    IResponse get_assignment();
    IResponse get_option(IKeyword option);
    IResponse get_info(IKeyword option);
}
