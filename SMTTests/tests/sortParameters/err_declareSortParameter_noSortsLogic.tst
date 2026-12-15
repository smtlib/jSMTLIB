; declare-sort-parameter in a logic that allows no new sorts (QF_LIA): jSMTLIB rejects it, as it rejects
; declare-sort; whether the standard allows it is open (see the issue). cvc5's acceptance is .lenient.
(set-info :smt-lib-version 2.7)
(set-logic QF_LIA)
(declare-sort-parameter T)
