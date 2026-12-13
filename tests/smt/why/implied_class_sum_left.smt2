; As `implied_class_sum`, but `(+ (+ u u) x)` against `(+ w y)`: the class
; of `u` and `w` sums to 1, not 0, and no literal given to arithmetic has a
; term of it, so the pair isn't probed; nor do the two applications have
; to be equal. Unknown (Z3: `sat`).
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const u Int)
(declare-const w Int)
(declare-const x Int)
(declare-const y Int)
(assert (= u w))
(assert (<= x y))
(assert (<= y x))
(assert (not (= (g (+ (+ u u) x)) (g (+ w y)))))
(check-sat)
