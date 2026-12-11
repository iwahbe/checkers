; The unit is in the sequence's class only through an equality.
(set-logic ALL)
(declare-const s (Seq Int))
(declare-const x Int)
(assert (= s (seq.unit x)))
(assert (not (= (seq.nth s 0) x)))
(check-sat)
