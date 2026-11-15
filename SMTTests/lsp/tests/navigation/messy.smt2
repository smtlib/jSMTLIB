; keep this comment
(set-logic QF_NIA)   (declare-fun x () Int)
(assert (and (> x 0) ; same line
  ; own line
  (< x 10) (> (+ x x x x x x x x x x x x) 0) (< (* x x x x x x x x x x x x) 1000000)))
(check-sat)
