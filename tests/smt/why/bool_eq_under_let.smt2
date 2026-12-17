; An equality of `Bool`s under a `let`: not an atom, so the e-graph isn't
; given it, and `(f p)` and `(f q)` aren't found equal: not proved (Z3
; proves it).
(set-logic ALL)
(declare-fun f (Bool) Int)
(declare-const p Bool)
(declare-const q Bool)
(assert (let ((b p)) (= b q)))
(assert (not (= (f p) (f q))))
(check-sat)
