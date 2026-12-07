# With z3: after sat, hovering over a constant shows its value, and a lens shows the model; a query that
# changes the assertions makes them no longer apply
requires z3-4.16.0
settings {"jsmtlib":{"args":["--solver","z3-4.16.0","--set-option",":produce-models true"]}}
open lia.smt2
run lia.smt2
hover lia.smt2 5 12
hover lia.smt2 6 13
hover lia.smt2 4 13
lenses lia.smt2
query lia.smt2 (get-value (x y))
query lia.smt2 (assert (< x 0))
hover lia.smt2 5 12
lenses lia.smt2
