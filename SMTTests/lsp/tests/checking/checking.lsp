# Checking as you type reports what jsmtlib --solver test reports.
# a sort error, with its exact range
open sortError.smt2
open undeclared.smt2
open logicNotSet.smt2
# checking continues after an error
open laterCommands.smt2
# an error and a warning; the warning is placed on the command being executed
open rdl.smt2
open unclosed.smt2
