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
# a failed declaration whose header is understood declares its name: later uses are checked against its
# signature (the (f true)), not reported as unknown; a header with an unknown sort declares nothing (#262)
open failedDeclarations.smt2
hover failedDeclarations.smt2 8 13
# likewise for a failed sort, sort parameter, datatype, define-funs-rec or par declare-fun: as much as is understood is declared; a constructor
# with an unknown selector sort (mk) is not, nor is a datatype whose sort is already declared (S) (#262)
open failedSorts.smt2
hover failedSorts.smt2 13 17
hover failedSorts.smt2 18 14
# a failed datatype none of whose constructors is understood, and a sort of a failed group with no datatype,
# still declare the sort, without constructors (#262)
open failedDatatypeNoConstructor.smt2
# failed sort declarations still declare the sort: a declare-sort the logic does not allow (S), one with an
# extra numeral, which did not parse (R, of arity 1); a sort parameter the logic does not allow, declared
# twice (once); a define-fun whose parameter list holds a sort, which did not parse, declares nothing
open failedMore.smt2
