; Each `<` ruled out by a literal that is its negation: `(< x y)` is
; assigned false, so the probe `x < y` conflicts with it alone, with no
; `Linear` step. `Split x y` suffices, and `(g x)` and `(g y)` are in one
; class.
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const x Int)
(declare-const y Int)
(assert (not (< x y)))
(assert (not (< y x)))
(assert (not (= (g x) (g y))))
(check-sat)
