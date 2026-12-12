; Arguments that are equal in the e-graph but in a class no literal given
; to arithmetic has: `u` and `w` are merged by `(= u w)`, so `(+ u 1)` and
; `(+ 1 w)` differ by `u - w`, 0 within the class. The pair is probed with
; the class literals `u <= w`, `u >= w`, so `(g (+ u 1))` and `(g (+ 1 w))`
; are in one class. Valid (Z3: `unsat`).
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const u Int)
(declare-const w Int)
(assert (= u w))
(assert (not (= (g (+ u 1)) (g (+ 1 w)))))
(check-sat)
