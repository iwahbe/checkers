; A class that forms only in a later round: `s` is equal to a
; concatenation by the constructor's injectivity, a step of the first
; round.
(set-logic ALL)
(declare-datatypes ((Box 0)) (((box (unbox (Seq Int))))))
(declare-const s (Seq Int))
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (= (box s) (box (seq.++ a b))))
(assert (< (seq.len s) (seq.len a)))
(assert (not false))
(check-sat)
