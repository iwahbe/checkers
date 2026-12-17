; Two `select` atoms in one class, one true and one false: `i = j`, so
; `(select a i)` is `(select a j)`.
(set-logic ALL)
(declare-const a (Array Int Bool))
(declare-const i Int)
(declare-const j Int)
(assert (= i j))
(assert (select a i))
(assert (not (select a j)))
(check-sat)
