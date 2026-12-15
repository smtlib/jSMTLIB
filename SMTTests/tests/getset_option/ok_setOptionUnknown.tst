; an unrecognized option is unsupported, not an error, and changes nothing; an unrecognized
; set-info attribute is accepted; get-info of it is unsupported (#207)
(set-option :zzz 1)
(get-option :zzz)
(set-info :zzz 1)
(get-info :zzz)
