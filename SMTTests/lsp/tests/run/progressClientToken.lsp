# A run given a token by the client reports progress with it and creates none
open sat.smt2
request workspace/executeCommand {"command":"jsmtlib.runSolver","workDoneToken":"client-token","arguments":[{"uri":"file:///lsp-tests/sat.smt2"}]}
progress
requests
