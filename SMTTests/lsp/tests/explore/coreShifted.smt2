

(set-logic QF_LIA)
(declare-fun x () Int)
(assert (! (> x 0) :named pos))
(assert (! (< x 10) :named small))
(assert (>= x (- 5)))
(assert (! (< x 0) :named neg))
(check-sat)
(get-info :name)
