; A label on an open term in a define-fun-rec or define-funs-rec body rejects the whole command:
; no label and no function is defined, even one from an earlier body (#244). z3 keeps them.
(set-logic ALL)
(declare-fun y () Bool)
(define-fun-rec g ((n Bool)) Bool (! (not n) :named pn))
(assert (g true))
(assert pn)
(define-funs-rec ((m1 ((n Bool)) Bool) (m2 ((n Bool)) Bool)) ((! (not y) :named b1) (! (and n y) :named b2)))
(assert (m1 true))
(assert b1)
(declare-fun b1 () Int)
(declare-fun g () Int)
(check-sat)
