; An equality arithmetic implies, between the arguments of two predicates:
; `x <= y` and `y <= x` make `x` and `y` equal (`Split x y`, each `<`
; ruled out by a `Linear` step), so `(p x)` and `(p y)` are in one class.
(set-logic ALL)
(declare-fun p (Int) Bool)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (<= y x))
(assert (p x))
(assert (not (p y)))
(check-sat)
