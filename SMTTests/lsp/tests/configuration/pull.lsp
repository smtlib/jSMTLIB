# A client that answers workspace/configuration: the server pulls the jsmtlib section after initialized,
# and again on each change notification, whose payload it then ignores
capabilities {"workspace":{"configuration":true}}
configuration {"args":["--relax"]}
initialize
requests
open rdl.smt2
# the notification says --relax, but the pulled value (no options) wins
configuration {"args":[]}
settings {"jsmtlib":{"args":["--relax"]}}
diagnostics rdl.smt2
requests
