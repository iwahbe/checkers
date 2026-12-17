; Nothing of a product's value where its factors' are known: not proved
; (Z3 proves it).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (= x 2))
(assert (= y 3))
(assert (not (= (* x y) 6)))
(check-sat)
