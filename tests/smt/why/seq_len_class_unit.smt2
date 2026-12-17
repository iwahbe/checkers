; A unit in the class of a measured sequence: `s` is `(seq.unit x)`, so its
; length is 1.
(set-logic ALL)
(declare-const s (Seq Int))
(declare-const x Int)
(assert (= s (seq.unit x)))
(assert (not (= (seq.len s) 1)))
(assert (not false))
(check-sat)
