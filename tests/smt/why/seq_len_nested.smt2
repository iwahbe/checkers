; A concatenation inside a concatenation: the steps at the outer one's parts
; follow them down, so the inner one's `LenConcat` comes in the same round.
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (< (seq.len (seq.++ (seq.++ a b) (seq.unit 1))) (+ (seq.len a) 1)))
(assert (not false))
(check-sat)
