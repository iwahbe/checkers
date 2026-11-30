(set-logic ALL)
(declare-const x Int)
(assert (not (= (div x 1) x)))
(check-sat)
