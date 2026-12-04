; `ModBelowNeg`: by a negative term `y`, a remainder is below `(- y)`.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (< y 0))
(assert (not (< (mod x y) (- y))))
(check-sat)
