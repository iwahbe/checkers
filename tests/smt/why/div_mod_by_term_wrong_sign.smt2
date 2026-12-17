; By a negative term `y`, a remainder may be `y` or more: `ModBelowPos`'s
; bound is for a positive `y`, so this is not proved (Z3 answers `sat`).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (< y 0))
(assert (not (< (mod x y) y)))
(check-sat)
