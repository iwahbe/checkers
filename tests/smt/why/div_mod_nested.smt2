; A `div` inside a `div`: each is `x` by its divisor, so `x` is 6 times the
; outer quotient, 2 times the outer remainder, and the inner remainder.
(set-logic ALL)
(declare-const x Int)
(assert (not (= x (+ (* 6 (div (div x 2) 3)) (+ (* 2 (mod (div x 2) 3)) (mod x 2))))))
(check-sat)
