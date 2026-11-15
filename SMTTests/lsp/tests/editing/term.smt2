(set-logic QF_LIA)
(declare-fun count () Int)
(declare-const cap Int)
(define-fun cube ((n Int)) Int (* n n n))
(assert (let ((cx count) (cy cap)) (< c