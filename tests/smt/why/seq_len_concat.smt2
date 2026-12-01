; A concatenation of three is as long as its parts together (`LenConcat`
; over the argument list).
(set-logic ALL)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(declare-const c (Seq Int))
(assert (not (= (seq.len (seq.++ a b c)) (+ (seq.len a) (+ (seq.len b) (seq.len c))))))
(check-sat)
