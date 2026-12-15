; OPTIONS: --relax --solver test
; (what id...) answers one string literal (#81), one line per id: a sort's definition, each
; declaration of a function, or -no entry-. A " in an id is doubled inside the string.
; (what) answers only from the test solver's symbol table, hence --solver test.
(set-logic QF_UF)
(declare-sort S 0)
(declare-fun f (S) Bool)
(declare-const |a"b| S)
(what f S |a"b| nosuch)
(what)
