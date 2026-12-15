; AUFLIRA has QF_LRA's coefficients: m, (- m), d, (- d), or (/ c n) with c an integer coefficient m or (- m).
; (- (- 2.0)) and (- (/ 1 2)) are not coefficients, so the first two products are outside the logic (#258);
; the last is in it.
(set-logic AUFLIRA)
(declare-const x Real)
(assert (= (* (- (- 2.0)) x) 0.0))
(assert (= (* (- (/ 1 2)) x) 0.0))
(assert (= (* (- 2.0) x) 0.0))
