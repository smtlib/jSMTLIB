; OPTIONS: --solver altergo --pipeline
; A check-sat answer arrives in place of the response to set-logic (which alt-ergo answers with
; nothing) and its barrier: set-logic is taken as done, and the answer is out of step.
(set-logic QF_UF)
(check-sat)
