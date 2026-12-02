; The gate after a round whose assignment equality rules out: `(f a)` and
; `(f b)` unequal with `a` and `b` equal is a congruence conflict, so the
; disjunction's other side holds, and only the classes, looked in after,
; rule it out.
(set-logic ALL)
(declare-fun f ((Seq Int)) Int)
(declare-const s (Seq Int))
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (= a b))
(assert (= s (seq.++ a b)))
(assert (or (not (= (f a) (f b))) (< (seq.len s) (seq.len a))))
(assert (not false))
(check-sat)
