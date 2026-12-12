; An equality arithmetic implies, `x = y` from `x <= y` and `y <= x`, between
; the arguments of two applications that are terms, not predicates: `(g x)`
; and `(g y)` are in one class, so the equality assigned false between them
; is a conflict. `implied_predicate` is the same through two predicates
; with different values.
(set-logic ALL)
(declare-sort U 0)
(declare-fun g (Int) U)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (<= y x))
(assert (not (= (g x) (g y))))
(check-sat)
