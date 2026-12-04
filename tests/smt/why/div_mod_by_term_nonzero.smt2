; `ModNonnegBy`, where all that is known of `y` is that it isn't 0.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (not (= y 0)))
(assert (not (>= (mod x y) 0)))
(check-sat)
