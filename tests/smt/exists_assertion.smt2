(set-logic ALL)
(declare-fun f (Int) Int)
(assert (exists ((a Int)) (> (f a) 0)))
(check-sat)
