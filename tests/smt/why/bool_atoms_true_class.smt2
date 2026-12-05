; An atom's value doesn't put it in one class with `true`: `(select a i)`
; is true, but `(f (select a i))` isn't `(f true)`: not proved (Z3 proves
; it).
(set-logic ALL)
(declare-const a (Array Int Bool))
(declare-const i Int)
(declare-fun f (Bool) Int)
(assert (select a i))
(assert (not (= (f (select a i)) (f true))))
(check-sat)
