; QF_IDL: as in QF_RDL, (distinct x y z) is allowed when every pair of its arguments is a QF_IDL atom
(set-logic QF_IDL)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (distinct x y z))
