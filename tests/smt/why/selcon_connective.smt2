; A field of sort `Bool` that is a connective: `SelCon`'s equality makes
; it true, and its structure clauses (`bool_structure` expands it) split it
; into `u` and `v`, so `u` holds.
(set-logic ALL)
(declare-datatypes ((B 0)) (((mk (flag Bool)))))
(declare-const u Bool)
(declare-const v Bool)
(assert (flag (mk (and u v))))
(assert (not u))
(check-sat)
