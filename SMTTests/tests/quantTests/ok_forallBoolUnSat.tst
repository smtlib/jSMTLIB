(set-logic ALL)
(assert (forall ((q Bool)) (not q)))
(check-sat)
