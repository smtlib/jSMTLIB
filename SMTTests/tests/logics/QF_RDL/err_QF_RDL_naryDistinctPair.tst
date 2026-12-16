; QF_RDL: an n-ary distinct is allowed only if every pair of its arguments is a QF_RDL atom; (distinct x (- y z))
; is not one
(set-logic QF_RDL)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (distinct x y (- y z)))
