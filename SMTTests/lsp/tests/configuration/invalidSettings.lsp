# Invalid settings are reported and ignored; the launch layer stays in force
launch --relax
initialize
settings {"jsmtlib":{"args":["--timeout","abc"]}}
message
settings {"jsmtlib":{"args":["foo.smt2"]}}
message
settings {"jsmtlib":{"args":["--relax",5]}}
message
settings {"jsmtlib":{"args":"--relax"}}
message
# settings without a jsmtlib section, or without args, are ignored
settings {"other":{"args":["--timeout","abc"]}}
settings {"jsmtlib":{}}
open rdl.smt2
