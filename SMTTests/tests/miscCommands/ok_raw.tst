; OPTIONS: --relax
; raw sends its text to the solver unchanged and returns the solver's reply (#173); a solver
; that does not read SMT-LIB text (test, Simplify) answers unsupported
(set-logic QF_UF)
(declare-const p Bool)
(assert p)
(raw "(check-sat)")
(raw "(assert (not p))")
(check-sat)
