; A closed term in a define-fun body may be :named (SMT-LIB 2.7, 4.1.6); the label is defined (#244).
(set-logic ALL)
(declare-fun x () Int)
(define-fun c () Bool (! (> x 0) :named p))
(assert c)
(assert (not p))
(check-sat)
