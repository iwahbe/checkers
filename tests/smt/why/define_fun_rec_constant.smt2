; A recursive definition without parameters gets no equation: this one
; has no solution, and Z3 answers `sat`. The solver gives up.
(set-logic ALL)
(declare-const n Int)
(define-fun-rec f () Int (+ f 1))
(assert (not (> n 0)))
(check-sat)
