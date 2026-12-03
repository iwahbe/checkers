; A `mod` in each branch of an `ite` term: the steps are made at both, but
; arithmetic takes the `ite` term as opaque, so nothing ties it to them.
(set-logic ALL)
(declare-const x Int)
(assert (not (<= (ite (> x 0) (mod x 2) (mod x 3)) 2)))
(check-sat)
