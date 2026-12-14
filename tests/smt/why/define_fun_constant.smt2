; A `define-fun` without parameters names a value, as `ckc` names a
; `let`'s: `d` is `n + 1`, so it is more than `n`. `Define` gives the
; equation `(= d (+ n 1))`, which arithmetic uses.
(set-logic ALL)
(declare-const n Int)
(define-fun d () Int (+ n 1))
(assert (not (> d n)))
(check-sat)
