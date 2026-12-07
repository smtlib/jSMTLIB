# With z3: after sat, hover shows the model value of a closed term (or constant) whose names are in scope at
# the end of the run; not of a term with a free bound name, a literal, or a name declared in a popped scope.
# Inlay hints skip constants of popped scopes too.
requires z3-4.16.0
settings {"jsmtlib":{"args":["--solver","z3-4.16.0","--set-option",":produce-models true"]}}
open terms.smt2
run terms.smt2
# (= x 3) from its head; x; the literal 3 (no value)
hover terms.smt2 9 10
hover terms.smt2 9 12
hover terms.smt2 9 14
# w of the popped scope, at a use and at its declaration (no value); the later w, likewise (a value)
hover terms.smt2 5 12
hover terms.smt2 4 16
hover terms.smt2 12 9
hover terms.smt2 7 16
# (+ n 1) and (* y 2) and (f k) have free bound names (no value); (+ x 1), the let and the forall are closed
hover terms.smt2 8 30
hover terms.smt2 10 31
hover terms.smt2 11 43
hover terms.smt2 10 19
hover terms.smt2 10 10
hover terms.smt2 11 10
request textDocument/inlayHint {"textDocument":{"uri":"file:///lsp-tests/terms.smt2"},"range":{"start":{"line":0,"character":0},"end":{"line":13,"character":0}}}
