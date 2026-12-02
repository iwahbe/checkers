; An equality conflict in the round after the classes are looked in:
; `LenConcat` of `s`'s class joins `(seq.len s)` to the sum, which the
; assignment has unequal to it.
(set-logic ALL)
(declare-const s (Seq Int))
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (= s (seq.++ a b)))
(assert (not (= (seq.len s) (+ (seq.len a) (seq.len b)))))
(assert (not false))
(check-sat)
