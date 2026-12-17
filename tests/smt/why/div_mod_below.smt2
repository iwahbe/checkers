; `ModBelow`: a remainder by 5 is at most 4.
(set-logic ALL)
(declare-const x Int)
(assert (not (<= (mod x 5) 4)))
(check-sat)
