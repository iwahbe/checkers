; The element only inside a comparison: the length pass's walk finds the
; `seq.nth`, and the element pass adds it to the e-graph.
(set-logic ALL)
(declare-const x Int)
(assert (< (seq.nth (seq.unit x) 0) x))
(assert (not false))
(check-sat)
