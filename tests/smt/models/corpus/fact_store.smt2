(set-logic ALL)
; Every assertion holds, by unfolding `f`, which never reads its argument;
; but the argument stores at a datatype index sort, where the normal forms
; can't store, so in the meaning it has no value: `refutes` refuses.
(declare-datatypes ((D 0)) (((da) (db))))
(declare-const x Int)
(define-fun f ((a (Array D Int))) Int x)
(assert (= (f (store ((as const (Array D Int)) 0) da 1)) x))
(assert (not false))
(check-sat)
(get-value (x))
