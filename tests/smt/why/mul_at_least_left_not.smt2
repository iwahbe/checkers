; Not `MulAtLeastLeft`'s: `y` may be 0, and then the product is below
; `x` where `x` is positive; not proved (Z3 answers `sat`).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (>= y 0))
(assert (>= x 0))
(assert (not (>= (* x y) x)))
(check-sat)
