; `MulNonpos`: a product of two terms, neither positive, isn't negative.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (<= x 0))
(assert (<= y 0))
(assert (not (>= (* x y) 0)))
(check-sat)
