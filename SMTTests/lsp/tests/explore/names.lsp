# Naming assertions for unsat cores: the assertion at the range gets a name from its line (aN, made unique
# against the document's symbols, here a4 being taken); the source action names every unnamed assertion;
# named ones are left alone; "only" limits the kinds offered
open unnamed.smt2
request textDocument/codeAction {"textDocument":{"uri":"file:///lsp-tests/unnamed.smt2"},"range":{"start":{"line":3,"character":2},"end":{"line":3,"character":2}},"context":{"diagnostics":[]}}
request textDocument/codeAction {"textDocument":{"uri":"file:///lsp-tests/unnamed.smt2"},"range":{"start":{"line":4,"character":2},"end":{"line":4,"character":2}},"context":{"diagnostics":[],"only":["refactor"]}}
request textDocument/codeAction {"textDocument":{"uri":"file:///lsp-tests/unnamed.smt2"},"range":{"start":{"line":5,"character":20},"end":{"line":5,"character":20}},"context":{"diagnostics":[],"only":["source"]}}
