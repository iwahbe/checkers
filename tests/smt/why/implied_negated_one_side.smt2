; One `<` ruled out by its negation (`(< x y)` assigned false), the other
; by arithmetic (`x <= y`): `x` and `y` are equal, so are `(g x)` and
; `(g y)`.
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (not (< x y)))
(assert (not (= (g x) (g y))))
(check-sat)
