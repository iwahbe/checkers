; Two applications that differ at two positions, each pair made equal by
; arithmetic: `(x, y)` and `(u, w)` are both probed, so `(h x u)` and
; `(h y w)` are in one class. Valid (Z3: `unsat`).
(set-logic ALL)
(declare-sort U 0)
(declare-fun h (Int Int) U)
(declare-const x Int)
(declare-const y Int)
(declare-const u Int)
(declare-const w Int)
(assert (<= x y))
(assert (<= y x))
(assert (<= u w))
(assert (<= w u))
(assert (not (= (h x u) (h y w))))
(check-sat)
