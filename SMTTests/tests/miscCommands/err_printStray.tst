; OPTIONS: --print comments
; --print reports a stray ")" in place of it, and the command after it on its line starts a line (#92)
(set-logic QF_LIA)
) (declare-const x Int) ; after the stray
(assert (> x 0))
