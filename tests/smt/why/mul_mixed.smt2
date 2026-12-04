; `MulMixed`: a product of a term that isn't negative and one that isn't
; positive isn't positive.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 0))
(assert (<= y 0))
(assert (not (<= (* x y) 0)))
(check-sat)
