# With z3: after sat, each declared constant shows its value after its declaration (inlay hints), for the
# requested range only; not before a run, and not once the answer no longer applies
requires z3-4.16.0
settings {"jsmtlib":{"args":["--solver","z3-4.16.0","--set-option",":produce-models true"]}}
open model.smt2
request textDocument/inlayHint {"textDocument":{"uri":"file:///lsp-tests/model.smt2"},"range":{"start":{"line":0,"character":0},"end":{"line":8,"character":0}}}
run model.smt2
request textDocument/inlayHint {"textDocument":{"uri":"file:///lsp-tests/model.smt2"},"range":{"start":{"line":0,"character":0},"end":{"line":8,"character":0}}}
request textDocument/inlayHint {"textDocument":{"uri":"file:///lsp-tests/model.smt2"},"range":{"start":{"line":2,"character":0},"end":{"line":2,"character":5}}}
query model.smt2 (assert (> x 1))
request textDocument/inlayHint {"textDocument":{"uri":"file:///lsp-tests/model.smt2"},"range":{"start":{"line":0,"character":0},"end":{"line":8,"character":0}}}
