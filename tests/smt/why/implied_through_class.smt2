; An argument that arithmetic sees only through its class: `x` is equal to
; `w` in the e-graph, and `w <= y`, `y <= w` make `w` and `y` equal, so `x`
; and `y` are, and `(g x)` and `(g y)` are in one class.
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const w Int)
(declare-const x Int)
(declare-const y Int)
(assert (= x w))
(assert (<= w y))
(assert (<= y w))
(assert (not (= (g x) (g y))))
(check-sat)
