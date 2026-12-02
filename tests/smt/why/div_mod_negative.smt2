; By a negative numeral, written `(- 3)`: the remainder is still from 0 to
; `|k| - 1`, and `x` is `-3` times the quotient plus it.
(set-logic ALL)
(declare-const x Int)
(assert (not (and (>= (mod x (- 3)) 0) (<= (mod x (- 3)) 2) (= x (+ (* (- 3) (div x (- 3))) (mod x (- 3)))))))
(check-sat)
