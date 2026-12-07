# Invalid extra options, and a document that is not open, are errors
open sat.smt2
run sat.smt2 ["--timeout","abc"]
run none.smt2
request workspace/executeCommand {"command":"jsmtlib.runSolver","arguments":[]}
request workspace/executeCommand {"command":"jsmtlib.noSuchCommand","arguments":[{"uri":"file:///lsp-tests/sat.smt2"}]}
# cancelling when nothing is running answers false
request workspace/executeCommand {"command":"jsmtlib.cancelRun","arguments":[{"uri":"file:///lsp-tests/sat.smt2"}]}
