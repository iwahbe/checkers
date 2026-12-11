; An equality arithmetic implies between an argument that is a sum and one
; that is a constant: `(+ x 1)` and `y` from `y - 1 <= x <= y - 1`.
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const x Int)
(declare-const y Int)
(assert (<= (- y 1) x))
(assert (<= x (- y 1)))
(assert (not (= (g (+ x 1)) (g y))))
(check-sat)
