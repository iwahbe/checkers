(set-logic ALL)
; Every assertion holds; `h`, never called, reads an array at an `Int`
; index, where the normal forms are only the arrays with finitely many
; stores: `refutes` refuses a definition that computes with an array.
(declare-const x Int)
(define-fun h ((a (Array Int Int))) Int (select a 0))
(assert (= x x))
(assert (not false))
(check-sat)
(get-value (x))
