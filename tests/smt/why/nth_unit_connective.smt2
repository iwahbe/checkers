; A unit's element 0 is a connective: `NthUnit`'s equality makes the
; element true, and the element's own structure clauses (`bool_structure`
; expands it) split it into `u` and `v`, so `u` holds.
(set-logic ALL)
(declare-const u Bool)
(declare-const v Bool)
(assert (seq.nth (seq.unit (and u v)) 0))
(assert (not u))
(check-sat)
