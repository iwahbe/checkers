(set-logic ALL)
(declare-fun f (Int) Int)
(assert (not (forall ((a Int)) (>= (f a) 0))))
(check-sat)
