; With one constructor, a selector's argument has the shape with no tester:
; pairs with equal fields are equal.
(set-logic ALL)
(declare-sort U 0)
(declare-datatypes ((P 0)) (((mk (fst U) (snd U)))))
(declare-const p P)
(declare-const q P)
(assert (= (fst p) (fst q)))
(assert (= (snd p) (snd q)))
(assert (not (= p q)))
(check-sat)
