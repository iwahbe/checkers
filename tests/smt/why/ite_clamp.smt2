; An `ite` term clamped at 10: `n` where `n <= 10`, else 10. Either way it
; is at most 10: `IteThen` and `IteElse` give the equations, the search
; splits on the condition.
(set-logic ALL)
(declare-const n Int)
(assert (>= n 0))
(assert (not (<= (ite (not (> n 10)) n 10) 10)))
(check-sat)
