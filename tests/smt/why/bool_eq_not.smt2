; Not by an equality of `Bool`s: `p = q` says nothing of `(f r)`, so
; `(f p)` and `(f r)` may differ; not proved (Z3 answers `sat`).
(set-logic ALL)
(declare-fun f (Bool) Int)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (= p q))
(assert (not (= (f p) (f r))))
(check-sat)
