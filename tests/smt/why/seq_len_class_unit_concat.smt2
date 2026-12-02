; A class with a unit and a concatenation at once: `s`, measured, is
; both, so the gate makes `LenUnit` and `LenConcat` in that one class,
; and the lengths of `a` and `b` add up to 1.
(set-logic ALL)
(declare-const s (Seq Int))
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(declare-const x Int)
(assert (= s (seq.unit x)))
(assert (= s (seq.++ a b)))
(assert (>= (seq.len s) 0))
(assert (not (= (+ (seq.len a) (seq.len b)) 1)))
(assert (not false))
(check-sat)
