; QF_RDL: (distinct x y z) abbreviates the pairwise atoms (distinct x y), (distinct x z) and (distinct y z), so
; jSMTLIB allows it when every pair is a QF_RDL atom (the logic's text does not settle this; see the issue)
(set-logic QF_RDL)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (distinct x y z))
