; OPTIONS: --typecheck
; With --typecheck, a real solver also gets the version check: declare-const requires SMT-LIB V2.5 (#264)
(set-info :smt-lib-version 2.0)
(declare-const x Int)
