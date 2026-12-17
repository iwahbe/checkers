; A `mod` in each branch of an `ite` term: the division steps at both, and
; the `ite` steps, which tie the term to the branch its condition picks.
(set-logic ALL)
(declare-const x Int)
(assert (not (<= (ite (> x 0) (mod x 2) (mod x 3)) 2)))
(check-sat)
