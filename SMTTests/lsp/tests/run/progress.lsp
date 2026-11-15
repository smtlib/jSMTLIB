# With a client that accepts window/workDoneProgress/create, a run reports its progress as the
# check-sat commands answered out of those in the document
capabilities {"window":{"workDoneProgress":true}}
open twoQueries.smt2
run twoQueries.smt2
progress
requests
