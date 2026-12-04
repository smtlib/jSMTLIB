; A closed :named term in a define-fun-rec body may call the function being defined: the label is
; defined along with the function, as z3 does, though SMT-LIB 4.1.6 read literally defines it first (#248).
(set-logic ALL)
(define-fun-rec g ((n Bool)) Bool (ite n false (! (g true) :named p)))
(assert p)
(check-sat)
