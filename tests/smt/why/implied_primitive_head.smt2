; A primitive head, end to end: `div` by a term is one term to arithmetic,
; so `(div z x)` and `(div z y)` are paired; `x` and `y` are equal, so they
; are in one class. Valid (Z3: `unsat`).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (<= x y))
(assert (<= y x))
(assert (not (= (div z x) (div z y))))
(check-sat)
