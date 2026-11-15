; a comment block
; over two lines
(set-logic QF_LIA)
(declare-fun x () Int)
(define-fun double ((n Int)) Int
  (+ n n))
(push 1)
(declare-fun y () Int)
(push 1)
(assert (> (double y) x))
(pop 1)
(pop 1)
(push 1)
(declare-const z Int)
(check-sat)
