; Under a `let`, the `mod` isn't walked: not proved (Z3 proves it).
(set-logic ALL)
(declare-const x Int)
(assert (not (let ((r (mod x 5))) (>= r 0))))
(check-sat)
