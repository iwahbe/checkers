; By a term, nothing of the quotient: `x` as `y` times it plus the remainder
; is a product of two terms, so this is not proved (Z3 proves it).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (> y 0))
(assert (not (= x (+ (* y (div x y)) (mod x y)))))
(check-sat)
