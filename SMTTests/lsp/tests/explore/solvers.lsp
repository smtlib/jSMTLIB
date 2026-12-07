# With z3 and cvc5: comparing solvers runs each on the document and lists its answers by line, leaving the
# document's own session alone; an unknown solver fails only its own entry
requires z3-4.16.0
requires cvc5-1.3.2
open model.smt2
compare model.smt2 {"solvers":["z3-4.16.0","cvc5-1.3.2","nosuchsolver"],"parallel":1}
command jsmtlib.session model.smt2
compare model.smt2 {}
