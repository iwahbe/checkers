; Two applications that differ at two positions, one of them arguments no
; comparison has (`u`, `w`): no equality of `x` and `y` could make them
; congruent, so no pair is probed. Unknown (Z3: `sat`).
(set-logic ALL)
(declare-sort U 0)
(declare-fun h (Int Int) U)
(declare-const x Int)
(declare-const y Int)
(declare-const u Int)
(declare-const w Int)
(assert (<= x y))
(assert (<= y x))
(assert (not (= (h x u) (h y w))))
(check-sat)
