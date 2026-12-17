; Not `MulAtLeastRight`'s: `y` may be negative, and then the product is
; below it where `x` is 2 or more; not proved (Z3 answers `sat`).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 1))
(assert (>= y (- 1)))
(assert (not (>= (* x y) y)))
(check-sat)
