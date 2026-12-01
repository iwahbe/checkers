; A concatenation inside a concatenation: the inner one's length is a part
; the outer `LenConcat` names, so a later round adds its own.
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (< (seq.len (seq.++ (seq.++ a b) (seq.unit 1))) (+ (seq.len a) 1)))
(assert (not false))
(check-sat)
