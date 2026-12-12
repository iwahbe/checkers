; Arguments under `=`, a head arithmetic sees through, aren't probed: `x`
; and `y` are equal (`x <= y`, `y <= x`), but `(= x u)` and `(= y u)` aren't
; paired, so the e-graph never puts them in one class and `(q (= x u))`,
; `(q (= y u))` stay apart. Arithmetic rules out one of them true and the
; other false, but not both false (an atom's value doesn't put it in one
; class with `false`). Unknown (Z3: `unsat`).
(set-logic ALL)
(declare-fun q (Bool) Bool)
(declare-const x Int)
(declare-const y Int)
(declare-const u Int)
(assert (<= x y))
(assert (<= y x))
(assert (q (= x u)))
(assert (not (q (= y u))))
(check-sat)
