# With z3: the exploration commands. Before a run there is no session; after sat, the model (with each
# entry's declaration range), values of terms (an error spoils only its own term), and further models
# until unsat; the commands that need another answer are refused.
requires z3-4.16.0
settings {"jsmtlib":{"args":["--solver","z3-4.16.0","--set-option",":produce-models true","--set-option",":produce-unsat-cores true"]}}
open model.smt2
command jsmtlib.session model.smt2
command jsmtlib.model model.smt2
run model.smt2
command jsmtlib.session model.smt2
command jsmtlib.model model.smt2
command jsmtlib.getValues model.smt2 {"terms":["(+ x y)","(f x)","(g x)"]}
command jsmtlib.unsatCore model.smt2
command jsmtlib.nextModel model.smt2
lenses model.smt2
command jsmtlib.nextModel model.smt2
command jsmtlib.model model.smt2
# After unsat: the core, by name, with the named terms' and assertions' ranges, and every named assertion
# up to the query; the core script comments out the named assertions outside the core and ends at the query
open core.smt2
run core.smt2
command jsmtlib.unsatCore core.smt2
command jsmtlib.coreScript core.smt2
command jsmtlib.model core.smt2
# After check-sat-assuming, the core is the unsat assumptions
open assuming.smt2
run assuming.smt2 ["--set-option",":produce-unsat-assumptions true"]
command jsmtlib.unsatCore assuming.smt2
