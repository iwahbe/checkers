; A `mod` in each branch of an `ite` formula: either remainder is below its
; divisor.
(set-logic ALL)
(declare-const x Int)
(assert (not (ite (> x 0) (<= (mod x 2) 1) (<= (mod x 3) 2))))
(check-sat)
