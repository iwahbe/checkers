; `ModNonnegBy`: by a term that isn't 0, a remainder is at least 0.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (> y 0))
(assert (not (>= (mod x y) 0)))
(check-sat)
