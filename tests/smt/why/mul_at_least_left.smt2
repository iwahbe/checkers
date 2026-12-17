; `MulAtLeastLeft`: where `y` is at least 1 and `x` isn't negative, the
; product is at least `x`.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (>= y 1))
(assert (>= x 0))
(assert (not (>= (* x y) x)))
(check-sat)
