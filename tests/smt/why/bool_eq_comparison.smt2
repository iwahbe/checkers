; Congruence through a `Bool` argument the e-graph has only inside a
; comparison: `p = q`, so `(f p)` is `(f q)`, and `(f q) <= (f p)`.
(set-logic ALL)
(declare-fun f (Bool) Int)
(declare-const p Bool)
(declare-const q Bool)
(assert (= p q))
(assert (not (<= (f q) (f p))))
(check-sat)
