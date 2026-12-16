# Invalid extra options, and a document that is not open, are errors
open sat.smt2
run sat.smt2 ["--timeout","abc"]
run none.smt2
request workspace/executeCommand {"command":"jsmtlib.runSolver","arguments":[]}
request workspace/executeCommand {"command":"jsmtlib.noSuchCommand","arguments":[{"uri":"file:///lsp-tests/sat.smt2"}]}
# cancelling when nothing is running answers false
request workspace/executeCommand {"command":"jsmtlib.cancelRun","arguments":[{"uri":"file:///lsp-tests/sat.smt2"}]}
# a query needs its commands; a comparison's extra options are checked before any solver runs
command jsmtlib.query sat.smt2
compare sat.smt2 {"solvers":["z3-4.16.0"],"args":["--timeout","abc"]}
