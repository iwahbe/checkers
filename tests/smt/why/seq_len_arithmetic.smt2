; A length through `++`, used by arithmetic: `a ++ b` is no shorter than
; `a`, since `b`'s length isn't negative.
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (< (seq.len (seq.++ a b)) (seq.len a)))
(assert (not false))
(check-sat)
