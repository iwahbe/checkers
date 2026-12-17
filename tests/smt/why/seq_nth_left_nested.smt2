; A concatenation whose first part is a concatenation: `NthLeft` twice, the
; inner one in a later round, as many rounds as the concatenations nest.
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(declare-const c (Seq Int))
(declare-const i Int)
(assert (<= 0 i))
(assert (< i (seq.len a)))
(assert (not (= (seq.nth (seq.++ (seq.++ a b) c) i) (seq.nth a i))))
(check-sat)
