# With z3: after sat, hover shows no value for a constant that reset-assertions removed before the query,
# shows one for a constant declared after it, and none for a bound variable
requires z3-4.16.0
settings {"jsmtlib":{"args":["--solver","z3-4.16.0","--set-option",":produce-models true"]}}
open scopes.smt2
run scopes.smt2
hover scopes.smt2 2 16
hover scopes.smt2 6 12
hover scopes.smt2 7 30
