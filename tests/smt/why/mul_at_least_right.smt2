; `MulAtLeastRight`: where `x` is at least 1 and `y` isn't negative, the
; product is at least `y`.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 1))
(assert (>= y 0))
(assert (not (>= (* x y) y)))
(check-sat)
