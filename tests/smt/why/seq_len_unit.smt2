; A unit sequence has length 1 (`LenUnit`).
(set-logic ALL)
(declare-const x Int)
(assert (not (= (seq.len (seq.unit x)) 1)))
(check-sat)
