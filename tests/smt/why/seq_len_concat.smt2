; A concatenation of three is at least as long as its middle part:
; arithmetic over `LenConcat`'s three-part sum and each part's `LenNonneg`.
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(declare-const c (Seq Int))
(assert (< (seq.len (seq.++ a b c)) (seq.len b)))
(assert (not false))
(check-sat)
