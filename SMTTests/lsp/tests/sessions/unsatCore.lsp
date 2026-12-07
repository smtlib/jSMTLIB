# With z3: after unsat, a lens shows the unsat core
requires z3-4.16.0
settings {"jsmtlib":{"args":["--solver","z3-4.16.0","--set-option",":produce-unsat-cores true"]}}
open core.smt2
run core.smt2
lenses core.smt2
query core.smt2 (get-unsat-core)
