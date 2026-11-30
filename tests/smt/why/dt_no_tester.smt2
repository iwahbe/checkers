; Both testers false: unsatisfiable, since some tester holds, which the
; datatype steps leave out.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(assert (not (is-nil x)))
(assert (not (is-cons x)))
(assert (not false))
(check-sat)
