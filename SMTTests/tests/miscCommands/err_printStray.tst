; OPTIONS: --print comments
; --print prints a stray ")" in place, after the parser's error; the command after it on its line starts a line (#92)
(set-logic QF_LIA)
) (declare-const x Int) ; after the stray
(assert (> x 0))
