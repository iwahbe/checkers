; A field of sort Bool: the selector's equality is a connective, whose
; clauses the datatype steps add.
(set-logic ALL)
(declare-datatypes ((B 0)) (((mk (get Bool)))))
(declare-const x B)
(declare-const p Bool)
(assert (= x (mk p)))
(assert p)
(assert (not (get x)))
(assert (not false))
(check-sat)
