; By a term that may be 0, the remainder has no bound: `(mod x 0)` is any
; integer, so this is not proved (Z3 answers `sat`).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (not (>= (mod x y) 0)))
(check-sat)
