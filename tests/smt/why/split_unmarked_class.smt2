; An equality assigned false whose sides differ only by terms equal in the
; e-graph, in a class no literal given to arithmetic has: `u` and `w` are
; merged by `(= u w)`, so `(+ u 1)` and `(+ 1 w)` differ by `u - w`, 0
; within the class. `Split` is made for it, and arithmetic rules out both
; `<` with the class literals `u <= w`, `u >= w`. Valid (Z3: `unsat`).
(set-logic ALL)
(declare-const u Int)
(declare-const w Int)
(assert (= u w))
(assert (not (= (+ u 1) (+ 1 w))))
(check-sat)
