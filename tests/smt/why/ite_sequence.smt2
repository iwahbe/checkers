; An `ite` of sequences: either branch's length is at least 1, so the
; term's is.
(set-logic ALL)
(declare-const p Bool)
(declare-const a (Seq Int))
(assert (not (>= (seq.len (ite p (seq.unit 1) (seq.++ a (seq.unit 2)))) 1)))
(check-sat)
