; Arguments whose difference collects to the constant 0: `(+ x 1)` and
; `(+ 1 x)` aren't one term, but arithmetic rules out either `<` with no
; other literal, so `(g (+ x 1))` and `(g (+ 1 x))` are in one class.
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const x Int)
(assert (not (= (g (+ x 1)) (g (+ 1 x)))))
(check-sat)
