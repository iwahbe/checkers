; The index is 0 only through an equality: its class has the numeral 0.
(set-logic ALL)
(declare-const x Int)
(declare-const j Int)
(assert (= j 0))
(assert (not (= (seq.nth (seq.unit x) j) x)))
(check-sat)
