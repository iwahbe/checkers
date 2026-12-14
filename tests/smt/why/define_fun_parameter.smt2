; A `define-fun` with parameters is not unfolded at its calls (#893): only
; a constant's definition is an equation the search is given.
(set-logic ALL)
(declare-const n Int)
(define-fun succ ((x Int)) Int (+ x 1))
(assert (not (> (succ n) n)))
(check-sat)
