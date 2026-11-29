; x is its own tail: unsatisfiable by acyclicity, which the datatype steps
; leave out. Only the query's own tester asks for a shape (never a term a
; step introduced, such as (tl x)), so the rounds end: unknown, not out of
; work.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(declare-const y (L Int))
(declare-const a Int)
(declare-const b Int)
(assert (is-cons x))
(assert (= (tl x) x))
(assert (not false))
(check-sat)
