; Under a `let`, the product isn't walked: no step, so this is not
; proved (Z3 proves it).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 0))
(assert (>= y 0))
(assert (not (let ((p (* x y))) (>= p 0))))
(check-sat)
