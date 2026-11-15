# At most jsmtlib.maxSessions sessions are kept, the least recently used being closed first; 0 keeps none
settings {"jsmtlib":{"maxSessions":1}}
open sat.smt2
open twoQueries.smt2
run sat.smt2
run twoQueries.smt2
query sat.smt2 (check-sat)
query twoQueries.smt2 (check-sat)
messages
# lowering the limit closes sessions at once
settings {"jsmtlib":{"maxSessions":0}}
query twoQueries.smt2 (check-sat)
settings {"jsmtlib":{"maxSessions":-1}}
message
settings {"jsmtlib":{"maxSessions":"two"}}
message
