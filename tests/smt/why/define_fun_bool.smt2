; A `Bool` constant whose body is a conjunction: the search sees into it
; through the structure of its equation, as it does into a fact's.
(set-logic ALL)
(declare-const x Int)
(define-fun both () Bool (and (> x 0) (< x 10)))
(assert both)
(assert (not (< x 20)))
(check-sat)
