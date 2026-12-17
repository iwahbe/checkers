; Not a product's strict sign: where both factors are negative, the
; steps say it isn't negative, not that it is positive; not proved (Z3
; proves it).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (< x 0))
(assert (< y 0))
(assert (not (> (* x y) 0)))
(check-sat)
