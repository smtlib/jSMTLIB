# The jsmtlib.args setting is the third layer; a change rechecks the open documents
open rdl.smt2
settings {"jsmtlib":{"args":["--relax"]}}
diagnostics rdl.smt2
settings {"jsmtlib":{"args":[]}}
diagnostics rdl.smt2
