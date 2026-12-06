; An `ite` as a function's argument: equal branches make `f`'s values
; equal (the e-graph has the equation from either step).
(set-logic ALL)
(declare-fun f (Int) Int)
(declare-const p Bool)
(declare-const x Int)
(assert (not (= (f (ite p x x)) (f x))))
(check-sat)
