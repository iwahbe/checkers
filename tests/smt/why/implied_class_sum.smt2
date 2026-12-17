; A difference with a class that cancels beside one arithmetic bounds:
; `(+ u x)` and `(+ w y)` differ by `u - w + x - y`. `u` and `w` are equal
; in the e-graph (`(= u w)`), in a class no literal has, so their sum is 0;
; `x` and `y` are given to arithmetic, which makes them equal. So `(g (+ u
; x))` and `(g (+ w y))` are in one class. Valid (Z3: `unsat`).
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
(assert (not (= (g (+ u x)) (g (+ w y)))))
(check-sat)
