(set-logic ALL)
(declare-const n Int)
(assert (not (<= (ite (> n 10) 10 n) 10)))
(check-sat)
