; A closed term may be :named inside a definition with parameters; the label is defined (#244).
; cvc5 rejects any label inside a binder (#245).
(set-logic ALL)
(declare-fun y () Bool)
(define-fun f ((x Bool)) Bool (and x (! (not y) :named p)))
(assert (f true))
(assert (not p))
(check-sat)
