; The clamp of `ite_clamp`, under a `let`: the walk doesn't look there, so
; no step is made and the `ite` stays opaque.
(set-logic ALL)
(declare-const n Int)
(assert (>= n 0))
(assert (not (let ((m (ite (not (> n 10)) n 10))) (<= m 10))))
(check-sat)
