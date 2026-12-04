; `ModBelowPos`: by a positive term `y`, a remainder is below `y`.
; 6 steps: the fact, the goal, `ModBelowPos x y`, the `Linear` step
; refuting `y > 0` with `y <= 0`, the unit clause `y <= 0` (derived at
; level 0, as in `div_mod_by_term`), and the empty clause.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (> y 0))
(assert (not (< (mod x y) y)))
(check-sat)
