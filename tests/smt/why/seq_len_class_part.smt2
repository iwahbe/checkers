; A unit in the class of a part: `b`, a part of the measured `(seq.++ c b)`,
; is `(seq.unit x)`, so the concatenation's length is `c`'s and 1. No
; `(seq.len b)` is written: `b`'s class is looked in as a part's, in the
; round the concatenation is measured (a round sooner than if `b` were
; looked at only once `LenConcat`'s atoms bring `(seq.len b)`).
(set-logic ALL)
(declare-const b (Seq Int))
(declare-const c (Seq Int))
(declare-const x Int)
(assert (= b (seq.unit x)))
(assert (not (= (seq.len (seq.++ c b)) (+ (seq.len c) 1))))
(assert (not false))
(check-sat)
