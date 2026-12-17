; `ModNonneg`: a remainder is never negative.
(set-logic ALL)
(declare-const x Int)
(assert (not (>= (mod x 5) 0)))
(check-sat)
