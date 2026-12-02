; The gate after a round whose assignment equality rules out: the search
; takes the disjunction's second side first, `(f a)` and `(f b)` unequal
; with `a` and `b` equal, a congruence conflict; then the first, which
; only the classes, looked in after, rule out.
(set-logic ALL)
(declare-fun f ((Seq Int)) Int)
(declare-const s (Seq Int))
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (= a b))
(assert (= s (seq.++ a b)))
(assert (or (< (seq.len s) (seq.len a)) (not (= (f a) (f b)))))
(assert (not false))
(check-sat)
