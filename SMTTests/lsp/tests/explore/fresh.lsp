# With z3: a run's status is its last check-sat's answer even when commands that change the assertions
# follow it (here a pop); the exploration commands find names in the current text at once, even right
# after a change, before the debounced recheck
requires z3-4.16.0
settings {"jsmtlib":{"args":["--solver","z3-4.16.0","--set-option",":produce-unsat-cores true"]}}
open core.smt2
run core.smt2
edit core.smt2 coreShifted.smt2
command jsmtlib.unsatCore core.smt2
open popAfter.smt2
run popAfter.smt2
