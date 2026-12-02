; A concatenation under a `let`: the pass doesn't look there, and the
; search gives up.
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (let ((t (seq.++ a b))) (< (seq.len t) (seq.len a))))
(assert (not false))
(check-sat)
