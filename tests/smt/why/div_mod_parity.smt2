; A remainder by 2 is 0 or 1: the range, and integer reasoning between.
(set-logic ALL)
(declare-const x Int)
(assert (not (or (= (mod x 2) 0) (= (mod x 2) 1))))
(check-sat)
