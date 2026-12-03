; By a negative numeral, written `(- 3)`: the remainder is at most
; `|k| - 1` = 2, so `y` is at most 0; and a remainder of 0 makes `x` -3
; times the quotient.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (= (mod x (- 3)) (+ y 2)))
(assert (not (and (<= y 0) (=> (= (mod x (- 3)) 0) (= x (* (- 3) (div x (- 3))))))))
(check-sat)
