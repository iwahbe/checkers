; Equalities arithmetic implies, one under another: `x` and `y` are equal,
; so `(f x)` and `(f y)` are by congruence, and then `(g (f x))` and
; `(g (f y))`. Only the innermost pair is probed.
(set-logic ALL)
(declare-sort U 0)
(declare-fun f (Int) Int)
(declare-fun g (Int) U)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (<= y x))
(assert (not (= (g (f x)) (g (f y)))))
(check-sat)
