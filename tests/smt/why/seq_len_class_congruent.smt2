; A measured sequence in no equality: `(f a)` is only under `seq.len`, and
; congruence puts it in the class of `(f b)`, a unit.
(set-logic ALL)
(declare-fun f (Int) (Seq Int))
(declare-const a Int)
(declare-const b Int)
(declare-const x Int)
(assert (< (seq.len (f a)) 1))
(assert (= a b))
(assert (= (f b) (seq.unit x)))
(assert (not false))
(check-sat)
