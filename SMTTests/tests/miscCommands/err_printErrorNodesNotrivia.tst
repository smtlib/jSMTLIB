; OPTIONS: --print notrivia
; --print notrivia prints input that does not parse in place, after the parser's error (#92)
(set-logic QF_LIA)
)  ; stray
(declare-fun f (Int) Int 5)   ; extra
(declare-const x Int)
(assert (> y 0))
(assert (> x
    0)) ; ok
(check-sat
