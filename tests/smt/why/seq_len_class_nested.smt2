; A nested concatenation in the class of a measured sequence: its parts'
; lengths, the inner concatenation's among them, are measured too.
(set-logic ALL)
(declare-const s (Seq Int))
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (= s (seq.++ (seq.++ a b) (seq.unit 0))))
(assert (< (seq.len s) (+ (seq.len b) 1)))
(assert (not false))
(check-sat)
