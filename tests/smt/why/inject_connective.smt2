; Equal constructions whose `Bool` fields are a connective and a variable:
; `Inject`'s equality makes them equal, and the connective's structure
; clauses (`bool_structure` expands it) split it into `u` and `v`.
(set-logic ALL)
(declare-datatypes ((B 0)) (((mk (flag Bool)))))
(declare-const u Bool)
(declare-const v Bool)
(declare-const p Bool)
(assert (= (mk (and u v)) (mk p)))
(assert p)
(assert (not u))
(check-sat)
