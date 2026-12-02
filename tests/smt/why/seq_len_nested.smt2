; A concatenation inside a concatenation: the outer one's `LenConcat` brings
; the inner one's length, so its `LenConcat` comes the round after.
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (< (seq.len (seq.++ (seq.++ a b) (seq.unit 1))) (+ (seq.len a) 1)))
(assert (not false))
(check-sat)
