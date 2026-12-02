; A length as a function's argument: `(seq.len (seq.unit x))` is 1, so
; `f` gives the same at both.
(set-logic ALL)
(declare-fun f (Int) Int)
(declare-const x Int)
(assert (not (= (f (seq.len (seq.unit x))) (f 1))))
(assert (not false))
(check-sat)
