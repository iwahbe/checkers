; A unit's element 0 is its argument (`NthUnit`).
(set-logic ALL)
(declare-const x Int)
(assert (not (= (seq.nth (seq.unit x) 0) x)))
(check-sat)
