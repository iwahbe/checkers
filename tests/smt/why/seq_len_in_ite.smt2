; A length in a branch of an `ite`.
(set-logic ALL)
(declare-const p Bool)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (ite p (< (seq.len (seq.++ a b)) (seq.len a)) false))
(assert (not false))
(check-sat)
