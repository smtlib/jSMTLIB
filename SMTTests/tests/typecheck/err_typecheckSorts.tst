; OPTIONS: --typecheck
; With --typecheck, the test solver checks each command first, and one it rejects is not sent to a real solver (#264):
; the solver never gets the ill-sorted assertion (so check-sat is sat), y is undeclared after the pop, and the
; get-value and check-sat-assuming terms are checked
(set-option :produce-models true)
(set-logic QF_UF)
(declare-sort U 0)
(declare-const u U)
(declare-const x Bool)
(assert (and x u))
(push 1)
(declare-const y Bool)
(pop 1)
(assert y)
(check-sat-assuming (u))
(check-sat)
(get-value ((and x u)))
