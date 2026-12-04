; A define-fun that fails defines none of its labels (#244): a sort error, a duplicate label,
; and a label clashing with the defined name. z3 keeps the labels.
(set-logic ALL)
(declare-fun y () Bool)
(define-fun bad () Int (! (not y) :named s))
(assert s)
(define-fun d () Bool (and (! (not y) :named q) (! (not y) :named q)))
(assert q)
(define-fun r () Bool (! (not y) :named r))
(assert r)
(declare-fun s () Int)
(declare-fun q () Int)
(check-sat)
