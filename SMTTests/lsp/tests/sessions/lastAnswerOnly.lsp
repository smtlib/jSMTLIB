# With z3: only the last check-sat's answer applies to the session (here unsat, at line 6)
requires z3-4.16.0
settings {"jsmtlib":{"args":["--solver","z3-4.16.0","--set-option",":produce-models true"]}}
open twoAnswers.smt2
run twoAnswers.smt2
lenses twoAnswers.smt2
hover twoAnswers.smt2 3 12
