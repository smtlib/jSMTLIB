# jsmtlib.runSolverBatch on the .smt2 files of a folder (notes.txt does not match), read from disk; progress
# counts the documents finished; each document's solver errors are published as its diagnostics
capabilities {"window":{"workDoneProgress":true}}
batch batch {"parallel":2}
progress
diagnostics b.smt2
log
message
