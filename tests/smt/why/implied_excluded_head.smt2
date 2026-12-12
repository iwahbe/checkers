; Arguments under `+`, a head arithmetic sees through: `x <= y` and
; `y <= x` give nothing for `(+ x 1)` and `(+ y 1)` themselves, so they
; aren't probed; the `=` between them is arithmetic's own (`EqLe`, `EqGe`).
; Valid.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (<= y x))
(assert (not (= (+ x 1) (+ y 1))))
(check-sat)
