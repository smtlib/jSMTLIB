(set-logic QF_LIA) ; shares a line with a command
; block A
; block A, continued

; a single comment line
(declare-fun x () Int)
  ; an indented block
  ; continued
(define-fun f ((n Int)) Int
  ; inside a command
  ; folds with the command
  (+ n 1))
(assert (> x 0)) ; tail
; a block
; at the end of input
