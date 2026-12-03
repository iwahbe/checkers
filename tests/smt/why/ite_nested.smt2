; An `ite` inside an `ite`'s branch: the larger of three, at least each.
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (not (>= (ite (>= x y) (ite (>= x z) x z) (ite (>= y z) y z)) z)))
(check-sat)
