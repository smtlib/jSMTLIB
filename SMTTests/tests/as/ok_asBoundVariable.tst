; (as x S) where x is a bound variable of sort S: the qualifier agrees with the variable's sort
(set-logic ALL)
(assert (forall ((x (_ BitVec 8))) (= (as x (_ BitVec 8)) x)))
(assert (let ((y true)) (as y Bool)))
(check-sat)
