; A `Bool` argument: `p` is true, so `(f p)` is `(f true)`. The e-graph
; never puts a `Bool` atom in one class with `true` or `false`, so
; congruence doesn't see it: not proved (Z3 proves it).
(set-logic ALL)
(declare-fun p () Bool)
(declare-fun f (Bool) Int)
(assert p)
(assert (not (= (f p) (f true))))
(check-sat)
