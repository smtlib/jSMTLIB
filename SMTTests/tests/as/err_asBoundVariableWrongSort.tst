; (as x S) where x is a bound variable of another sort is an error
(set-logic ALL)
(assert (forall ((x (_ BitVec 8))) (as x Bool)))
(assert (let ((y true)) (= (as y (_ BitVec 8)) #x00)))
