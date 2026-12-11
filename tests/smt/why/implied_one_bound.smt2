; Only `x <= y`: arithmetic rules out `y < x` but not `x < y`, so `x` and
; `y` aren't made equal. Unknown (Z3: `sat`).
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (not (= (g x) (g y))))
(check-sat)
