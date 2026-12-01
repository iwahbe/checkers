; A length is never negative (`LenNonneg`).
(set-logic ALL)
(declare-const s (Seq Int))
(assert (< (seq.len s) 0))
(assert (not false))
(check-sat)
