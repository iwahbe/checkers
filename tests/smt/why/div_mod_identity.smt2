; `DivMod`: `x` is 3 times its quotient by 3 plus the remainder, so with
; the remainder 0 it is 3 times the quotient.
(set-logic ALL)
(declare-const x Int)
(assert (= (mod x 3) 0))
(assert (not (= x (* 3 (div x 3)))))
(check-sat)
