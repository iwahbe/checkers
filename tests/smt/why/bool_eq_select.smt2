; An equality of `Bool`s with a `select` side, given to the e-graph: with
; `i = j`, `(select a i)` and `(select a j)` are equal, so `p` and `q`
; are, though neither is an argument.
(set-logic ALL)
(declare-const a (Array Int Bool))
(declare-const i Int)
(declare-const j Int)
(declare-const p Bool)
(declare-const q Bool)
(assert (= (select a i) p))
(assert (= (select a j) q))
(assert (= i j))
(assert (not (= p q)))
(check-sat)
