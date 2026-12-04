; An equality of `Bool`s whose sides aren't arguments, given to the
; e-graph because their heads `h` and `k` are arguments' heads: `(h u)`
; is `(h v)` and `(k w)` is `(k z)`, so `(f (h v))` is `(f (k z))`.
(set-logic ALL)
(declare-fun f (Bool) Int)
(declare-fun h (Int) Bool)
(declare-fun k (Int) Bool)
(declare-const u Int)
(declare-const v Int)
(declare-const w Int)
(declare-const z Int)
(assert (= (h u) (k w)))
(assert (= u v))
(assert (= w z))
(assert (not (= (f (h v)) (f (k z)))))
(check-sat)
