; Equalities of `Bool`s given to the e-graph: `p = q`, `q = s` and
; `s = r` make `(f p)` and `(f r)` equal, through `s`, which is no
; argument.
(set-logic ALL)
(declare-fun f (Bool) Int)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(declare-const s Bool)
(assert (= p q))
(assert (= q s))
(assert (= s r))
(assert (not (= (f p) (f r))))
(check-sat)
