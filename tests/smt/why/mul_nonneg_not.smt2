; Not `MulNonneg`'s: `y` may be -1, so the product may be negative; not
; proved (Z3 answers `sat`).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 0))
(assert (>= y (- 1)))
(assert (not (>= (* x y) 0)))
(check-sat)
