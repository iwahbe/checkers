(set-logic ALL)
(declare-fun x () Int)
(assert (not (= (+ x) x)))
(check-sat)
