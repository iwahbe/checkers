(set-logic ALL)
(declare-fun x () Int)
(assert (not (>= (abs (- x 1)) 0)))
(check-sat)
