; OPTIONS: --relax --solver cvc5-1.3.2
; raw returns whatever the solver replies (#173): a value from a solver-specific command, and an
; error, which is the solver's own. The stub gives one reply line per command.
(set-logic ALL)
(raw "(simplify (+ 1 2))")
(raw "(pop 5)")
(raw "(get-info :name)")
