; Two sums of different terms: `(+ x u)` and `(+ y w)` differ by
; `x + u - y - w`, each term given to arithmetic, which bounds it by 0 both
; ways. Valid (Z3: `unsat`).
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const x Int)
(declare-const y Int)
(declare-const u Int)
(declare-const w Int)
(assert (<= (+ x u) (+ y w)))
(assert (<= (+ y w) (+ x u)))
(assert (not (= (g (+ x u)) (g (+ y w)))))
(check-sat)
