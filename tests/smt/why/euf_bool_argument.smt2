; Congruence through a `Bool` argument by an equality of `Bool`s:
; `p = q`, so `(f p)` is `(f q)`.
(set-logic ALL)
(declare-sort U 0)
(declare-fun f (Bool) U)
(declare-const p Bool)
(declare-const q Bool)
(assert (= p q))
(assert (not (= (f p) (f q))))
(check-sat)
