; A `select` under a `let`: the atom is the `let` as a whole, which isn't
; a predicate, so it is in no class with `(select a j)`: not proved (Z3
; proves it).
(set-logic ALL)
(declare-const a (Array Int Bool))
(declare-const i Int)
(declare-const j Int)
(assert (= i j))
(assert (let ((k i)) (select a k)))
(assert (not (select a j)))
(check-sat)
