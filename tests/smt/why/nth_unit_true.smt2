; A unit's element 0 is the constant `true`: its unit clause
; (`bool_structure` expands it) makes the element true.
(set-logic ALL)
(assert (not (seq.nth (seq.unit true) 0)))
(check-sat)
