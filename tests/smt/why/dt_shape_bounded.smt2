; x is its own tail: unsatisfiable by acyclicity, which the datatype steps
; leave out. The rounds end: unknown, not out of work. This pins that the
; rounds end; it can't tell apart shapes found once from shapes found again
; each round, since no datatype step applies a selector or tester to a term
; with no constructor application in its class.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(assert (is-cons x))
(assert (= (tl x) x))
(assert (not false))
(check-sat)
