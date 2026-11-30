(set-logic ALL)
; Every assertion holds: the fact's `lambda` is in the branch of the `ite`
; not taken. `refutes` refuses it for the `lambda`, and only that is
; counted, though `buildable`, which refuses a store the normal forms can't
; make, refuses a `lambda` too.
(declare-const x Int)
(assert (= (ite (= x 0) (select (lambda ((i Int)) i) 0) x) x))
(assert (not false))
(check-sat)
(get-value (x))
