; OPTIONS: --print all
; --print all reports a command that does not type-check in place of the command (#92)
(set-logic QF_LIA)
(declare-const x Int)
(assert   (> y 0)) ; not printed
(assert   (> x 0)) ; printed
