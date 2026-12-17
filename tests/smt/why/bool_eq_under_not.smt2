; An equality of `Bool`s whose sides are a connective over a `select` and
; an atom: `a = b`, so `(select a i)` is `(select b i)`, and `(not (select
; a i))` is `(not (select b i))`, which is `u`.
(set-logic ALL)
(declare-const a (Array Int Bool))
(declare-const b (Array Int Bool))
(declare-const i Int)
(declare-const u Bool)
(assert (= a b))
(assert (= (not (select a i)) u))
(assert (not (= (not (select b i)) u)))
(check-sat)
