; `ModBelowPos`'s bound used by arithmetic: below `y` is at most `y - 1`.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (> y 0))
(assert (not (<= (mod x y) (- y 1))))
(check-sat)
