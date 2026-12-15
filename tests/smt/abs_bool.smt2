(set-logic ALL)
(declare-fun p () Bool)
(assert (not (>= (abs p) 0)))
(check-sat)
