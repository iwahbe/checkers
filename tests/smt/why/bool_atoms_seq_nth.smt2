; Two `seq.nth` atoms in one class, one true and one false: `s = t`, so
; `(seq.nth s 0)` is `(seq.nth t 0)`.
(set-logic ALL)
(declare-const s (Seq Bool))
(declare-const t (Seq Bool))
(assert (= s t))
(assert (seq.nth s 0))
(assert (not (seq.nth t 0)))
(check-sat)
