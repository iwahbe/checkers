; A length through an equality: no `seq.len` is written around the
; concatenation, and the e-graph joins `(seq.len s)` to its length.
(set-logic ALL)
(declare-const s (Seq Int))
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (= s (seq.++ a b)))
(assert (< (seq.len s) (seq.len a)))
(assert (not false))
(check-sat)
