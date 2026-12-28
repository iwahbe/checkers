(set-option :produce-models true)
(set-option :timeout 60000)
(set-option :reproducible-resource-limit 200000)
(set-logic ALL)
(declare-fun |#std.core.not| (Bool) Bool)
(assert (forall ((|all0.0| Int)) (= (ite (not (|#std.core.not| (< |all0.0| 0))) false (<= (* |all0.0| 2) 511)) (ite (not (<= 0 |all0.0|)) false (< |all0.0| 256)))))
(assert (not false))
(check-sat)
;; reachable?
