; Not `MulAtLeastLeft`'s, by its other premise: `x` may be -1, and then
; the product is below `x` where `y` is 2 or more; not proved (Z3 answers
; `sat`).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (>= y 1))
(assert (>= x (- 1)))
(assert (not (>= (* x y) x)))
(check-sat)
