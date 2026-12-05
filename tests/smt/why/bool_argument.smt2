; A `Bool` argument by an atom's value: `p` is true, so `(f p)` is
; `(f true)`. The e-graph is given equalities of `Bool`s, but an atom's
; value never puts it in one class with `true` or `false`, so congruence
; doesn't see it: not proved (Z3 proves it).
(set-logic ALL)
(declare-fun p () Bool)
(declare-fun f (Bool) Int)
(assert p)
(assert (not (= (f p) (f true))))
(check-sat)
