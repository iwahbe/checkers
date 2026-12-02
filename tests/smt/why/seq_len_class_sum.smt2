; An equality that gives more than a unit's length: `s` is `a ++ a`, so its
; length is twice `a`'s.
(set-logic ALL)
(declare-const s (Seq Int))
(declare-const a (Seq Int))
(assert (= s (seq.++ a a)))
(assert (not (= (seq.len s) (+ (seq.len a) (seq.len a)))))
(assert (not false))
(check-sat)
