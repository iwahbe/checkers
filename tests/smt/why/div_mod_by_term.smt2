; `ModNonnegBy`: by a term that isn't 0, a remainder is at least 0.
; 8 steps: the fact, the goal, `ModNonnegBy x y`, `EqLe y 0` (`y = 0`
; gives `y <= 0`), the `Linear` step refuting `y > 0` with `y <= 0`, the
; unit clauses `y = 0` and `y <= 0` (a literal propagation assigns at
; level 0 from a longer clause is first derived as a clause of its own,
; `cdcl`), and the empty clause.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (> y 0))
(assert (not (>= (mod x y) 0)))
(check-sat)
