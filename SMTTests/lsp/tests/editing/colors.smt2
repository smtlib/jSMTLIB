; colors
(set-logic ALL)
(declare-fun f (Int) Int)
(declare-const c Int)
(define-fun g ((n Int)) Int (+ n (f c)))
(assert (! (let ((y 2)) (> (g y) 0)) :named a1))
(set-info :source "s")
(assert (= #b01 #b01))
