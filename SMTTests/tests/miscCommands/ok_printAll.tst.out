; OPTIONS: --print all
; --print all prints each command exactly as in the source, with the white space and comments
; around it, so a script with no errors prints as itself (#92)
(set-logic   QF_BV)   ; a comment after a command


(declare-const |a b| (_ BitVec 8))
    ; a comment before a command
(assert (and (bvult |a b| #x0A) (bvugt |a b| #b00000001) (distinct |a b| #x05) (= (bvand |a b| #x01) #x01)))
(assert (= |a b| ; a comment inside a command
           #x03))  (check-sat)

; a comment after the last command
