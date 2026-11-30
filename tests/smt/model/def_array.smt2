(set-logic ALL)
; Every assertion holds; `h`, never called, reads an array at an `Int`
; index. `refutes` refuses a definition that computes with an array.
(declare-const x Int)
(define-fun h ((a (Array Int Int))) Int (select a 0))
(assert (= x 1))
(assert (not false))
(check-sat)
(get-value (x))
