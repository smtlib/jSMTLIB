# "Run to here" runs the document through a chosen check-sat, so that the session holds that query's state
open twoQueries.smt2
lenses twoQueries.smt2
runTo twoQueries.smt2 4
# the session stopped before the push on line 5, so there is no level to pop
query twoQueries.smt2 (pop 1)
run twoQueries.smt2
query twoQueries.smt2 (pop 1)
runTo twoQueries.smt2 5
