(set-option :produce-models true)
(set-option :timeout 60000)
(set-option :reproducible-resource-limit 200000)
(set-logic ALL)
(assert (forall ((|all0.0| Int)) (= (> |all0.0| 0) (>= |all0.0| 1))))
(assert (not false))
(check-sat)
;; reachable?
