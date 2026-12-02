; Classes looked in twice: `s`'s class gives `LenConcat` of `(seq.++ a t)`,
; whose atoms bring `(seq.len t)`; only then is `t`'s class, with
; `(seq.unit x)`, looked in, before giving up a second time.
(set-logic ALL)
(declare-const s (Seq Int))
(declare-const a (Seq Int))
(declare-const t (Seq Int))
(declare-const x Int)
(assert (= s (seq.++ a t)))
(assert (= t (seq.unit x)))
(assert (not (= (seq.len s) (+ (seq.len a) 1))))
(assert (not false))
(check-sat)
