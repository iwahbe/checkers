; A unit's element 0 is its argument, a comparison: the equality `NthUnit`
; gives is between `Bool`s, one side not a predicate, and its structure
; clauses (`bool_structure`) make the element true where `x < 0` is.
(set-logic ALL)
(declare-const x Int)
(assert (< x 0))
(assert (not (seq.nth (seq.unit (< x 0)) 0)))
(assert (not false))
(check-sat)
