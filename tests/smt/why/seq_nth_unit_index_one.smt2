; A unit's element 1 is past its end: `NthUnit` is made only where the
; index's class has 0, and nothing is said here.
(set-logic ALL)
(declare-const x Int)
(assert (not (= (seq.nth (seq.unit x) 1) x)))
(check-sat)
