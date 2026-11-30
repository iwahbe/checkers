(set-logic ALL)
; Every assertion holds; `put`, never called, stores at a datatype index
; sort, where the normal forms can't store: `refutes` refuses it.
(declare-datatypes ((D 0)) (((da) (db))))
(declare-const x Int)
(define-fun put ((a (Array D Int))) (Array D Int) (store a da 1))
(assert (= x x))
(assert (not false))
(check-sat)
(get-value (x))
