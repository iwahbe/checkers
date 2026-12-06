; A unit's element 0 is its argument, a `Bool` (`NthUnit`): the equality
; of `Bool`s is taken apart as a connective.
(set-logic ALL)
(declare-const p Bool)
(assert (not (= (seq.nth (seq.unit p) 0) p)))
(check-sat)
