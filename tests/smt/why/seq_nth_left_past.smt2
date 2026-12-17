; Past the first part, `NthLeft`'s clause gives nothing: the bound
; `(< i (seq.len a))` isn't known, and the element may differ.
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(declare-const i Int)
(assert (<= 0 i))
(assert (<= i (seq.len a)))
(assert (not (= (seq.nth (seq.++ a b) i) (seq.nth a i))))
(check-sat)
