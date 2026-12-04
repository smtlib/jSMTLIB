; A :named term using a define-fun parameter is not closed: the define-fun is rejected,
; so neither f nor the label p is defined (#244).
(set-logic ALL)
(define-fun f ((x Bool)) Bool (! (not x) :named p))
(assert (f true))
(assert p)
(declare-fun p () Int)
(check-sat)
