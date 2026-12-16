; OPTIONS: --solver generic
; The solver closes its output instead of answering get-assertions.
(set-option :produce-assertions true)
(set-logic QF_UF)
(declare-fun p () Bool)
(assert p)
(get-assertions)
