; Inside its first part, a concatenation's element is that part's
; (`NthLeft`).
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(declare-const i Int)
(assert (<= 0 i))
(assert (< i (seq.len a)))
(assert (not (= (seq.nth (seq.++ a b) i) (seq.nth a i))))
(check-sat)
