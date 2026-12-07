# A run keeps its solver as the document's session: queries see the state the script built; errors are
# reported as in a script; closing the document ends the session
open sat.smt2
query sat.smt2 (check-sat)
run sat.smt2
query sat.smt2 (assert (not p)) (check-sat)
query sat.smt2 (assert q)
log
message
close sat.smt2
query sat.smt2 (check-sat)
