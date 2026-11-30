(set-logic ALL)
(declare-const x Int)
(assert (not (< (mod x 2) 2)))
(check-sat)
