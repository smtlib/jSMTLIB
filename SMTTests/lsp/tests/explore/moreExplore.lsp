# Exploration where it cannot go ahead. With cvc5 (z3 gives a model without it): without :produce-models,
# the model command says what to set, and there are no inlay hints.
requires cvc5-1.3.2
requires z3-4.16.0
settings {"jsmtlib":{"args":["--solver","cvc5-1.3.2"]}}
open noModels.smt2
run noModels.smt2
command jsmtlib.model noModels.smt2
request textDocument/inlayHint {"textDocument":{"uri":"file:///lsp-tests/noModels.smt2"},"range":{"start":{"line":0,"character":0},"end":{"line":4,"character":0}}}
# With z3 and models: a constant the model leaves out has no hint; the next model excludes the one constant's
# value; a model of functions only has no constants to exclude
settings {"jsmtlib":{"args":["--solver","z3-4.16.0","--set-option",":produce-models true"]}}
open oneConstant.smt2
run oneConstant.smt2
request textDocument/inlayHint {"textDocument":{"uri":"file:///lsp-tests/oneConstant.smt2"},"range":{"start":{"line":0,"character":0},"end":{"line":5,"character":0}}}
command jsmtlib.nextModel oneConstant.smt2
open functionsOnly.smt2
run functionsOnly.smt2
command jsmtlib.nextModel functionsOnly.smt2
