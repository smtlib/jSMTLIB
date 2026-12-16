# Hover on terms: a term too long for the hover is shown by its head; exists and lambda terms with their
# sorts; a match pattern that is a bare variable; a term in get-value
open hoverTerms.smt2
hover hoverTerms.smt2 5 9
hover hoverTerms.smt2 6 9
hover hoverTerms.smt2 8 14
hover hoverTerms.smt2 11 31
hover hoverTerms.smt2 13 15
# declaration is definition (SMT-LIB has no separate declarations)
request textDocument/declaration {"textDocument":{"uri":"file:///lsp-tests/hoverTerms.smt2"},"position":{"line":5,"character":30}}
# a theory symbol cannot be renamed
rename hoverTerms.smt2 13 16 plus
# an annotated assertion without :named is offered a name
request textDocument/codeAction {"textDocument":{"uri":"file:///lsp-tests/hoverTerms.smt2"},"range":{"start":{"line":13,"character":2},"end":{"line":13,"character":2}},"context":{"diagnostics":[],"only":["refactor"]}}
