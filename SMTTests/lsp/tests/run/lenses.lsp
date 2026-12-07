# A lens on each check-sat; after a run it shows that check-sat's answer, until the next edit
open twoQueries.smt2
lenses twoQueries.smt2
run twoQueries.smt2
diagnostics twoQueries.smt2
lenses twoQueries.smt2
change twoQueries.smt2 sat.smt2
lenses twoQueries.smt2
