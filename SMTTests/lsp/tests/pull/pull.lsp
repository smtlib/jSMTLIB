# A client that pulls diagnostics gets none pushed: it asks with textDocument/diagnostic (answered from
# the latest text, checked at once if need be) and is told by workspace/diagnostic/refresh when they
# change, here after the first check and after a run (whose errors are then included)
capabilities {"textDocument":{"diagnostic":{}},"workspace":{"diagnostics":{"refreshSupport":true}}}
initialize
open error.smt2
pull error.smt2
requests
run error.smt2
requests
pull error.smt2
change error.smt2 errorEdited.smt2
pull error.smt2
# a pull right after an edit, before its recheck: the new text is checked at once
edit error.smt2 error.smt2
pull error.smt2
