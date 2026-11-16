# SMT-LIB TextMate grammar

The grammar (`smtlib.tmLanguage.json`, scope `source.smtlib`) and language configuration shared by the
jSMTLIB editor clients, which copy them from a sibling jSMTLIB checkout when they are built. The grammar
colors lexically; the language server's semantic tokens refine it.

Test: `npm install` once, then `npm test` (scope assertions in `test/*.smt2`, run by
`vscode-tmgrammar-test`).
