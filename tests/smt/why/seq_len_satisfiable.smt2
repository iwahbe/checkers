; Lengths that can hold: no refutation, and the search gives up.
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (> (seq.len (seq.++ a b)) (seq.len a)))
(assert (not false))
(check-sat)
