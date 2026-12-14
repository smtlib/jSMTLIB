# Checking as you type reports what jsmtlib --solver test reports.
# a sort error, with its exact range
open sortError.smt2
open undeclared.smt2
open logicNotSet.smt2
# checking continues after an error
open laterCommands.smt2
# an error and a warning
open rdl.smt2
# warnings are placed on the text they concern: the version value, the attribute keyword
open warnings.smt2
# a command left unclosed ends where a line begins a command: one error, and the check-sat is checked (#263)
open unclosed.smt2
