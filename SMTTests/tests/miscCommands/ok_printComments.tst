; OPTIONS: --print comments,width=0
; --print comments prints each command from its source, single-spaced, keeping its comments (#92)
(set-logic   QF_BV)   ; a comment after a command


(declare-const |a b| (_ BitVec 8))
    ; a comment before a command
(assert (and (bvult |a b| #x0A) (bvugt |a b| #b00000001) (distinct |a b| #x05) (= (bvand |a b| #x01) #x01)))
(assert (= |a b| ; a comment inside a command
           #x03))  (check-sat)

; a comment after the last command
