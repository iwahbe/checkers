; Satisfiable: at `x` = 5 the term is 5, not 0. The steps rule out nothing
; more, and the answer stays `unknown`.
(set-logic ALL)
(declare-const x Int)
(assert (not (= (ite (<= x 0) 0 x) 0)))
(check-sat)
