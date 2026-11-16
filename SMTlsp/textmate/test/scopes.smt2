; SYNTAX TEST "source.smtlib" "SMT-LIB scopes"
(set-logic QF_BV)
;^^^^^^^^ keyword.control.command.smtlib
;          ^^^^^ variable.other.smtlib
; a comment
; <----------- comment.line.semicolon.smtlib
(set-option :produce-models true)
;           ^^^^^^^^^^^^^^^ constant.other.keyword.smtlib
;                           ^^^^ constant.language.boolean.smtlib
(declare-fun |odd name| () (_ BitVec 8))
;^^^^^^^^^^^ keyword.control.command.smtlib
;            ^^^^^^^^^^ variable.other.quoted.smtlib
;                           ^ keyword.other.reserved.smtlib
;                                    ^ constant.numeric.integer.smtlib
(assert (! (= x1 #x0f #b01 2.5 "a ""q"" b") :named a1))
;        ^ keyword.other.reserved.smtlib
;             ^^ variable.other.smtlib
;                ^^^^ constant.numeric.hex.smtlib
;                     ^^^^ constant.numeric.binary.smtlib
;                          ^^^ constant.numeric.decimal.smtlib
;                              ^^^^^^^^^^^ string.quoted.double.smtlib
;                                 ^^ constant.character.escape.smtlib
(assert (forall ((y Int)) (let ((z y)) (match z ((0 true) (_ false))))))
;        ^^^^^^ keyword.other.reserved.smtlib
;                          ^^^ keyword.other.reserved.smtlib
;                                       ^^^^^ keyword.other.reserved.smtlib
(assert (assert-like push))
;        ^^^^^^^^^^^ variable.other.smtlib
;                    ^^^^ variable.other.smtlib
(check-sat)
;^^^^^^^^^ keyword.control.command.smtlib
