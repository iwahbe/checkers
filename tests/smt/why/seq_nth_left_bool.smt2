; `NthLeft` with `Bool` elements: the concatenation's element 0 is its
; first part's, a unit of a comparison (`NthUnit`, through its equality's
; structure clauses). `NthLeft`'s own equality is between two `seq.nth`
; predicates, which one class gives one value.
(set-logic ALL)
(declare-const b (Seq Bool))
(declare-const x Int)
(assert (< x 0))
(assert (not (seq.nth (seq.++ (seq.unit (< x 0)) b) 0)))
(assert (not false))
(check-sat)
