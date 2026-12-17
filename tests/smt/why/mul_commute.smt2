; Nothing else of a product of two terms: `(* x y)` and `(* y x)` are two
; opaque terms, so this is not proved (Z3 proves it).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (not (= (* x y) (* y x))))
(check-sat)
