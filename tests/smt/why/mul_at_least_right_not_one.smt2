; Not `MulAtLeastRight`'s, by its other premise: `x` may be 0, and then
; the product is below `y` where `y` is positive; not proved (Z3 answers
; `sat`).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 0))
(assert (>= y 0))
(assert (not (>= (* x y) y)))
(check-sat)
