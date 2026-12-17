; A conflict through the goal that `lia.distinct` drops (#1024). With `b`
; and `c` eliminated, `b = a - w` and the goal give `-w >= 1`, and
; `c = a - w - 1` with `c <= t` assigned false gives the tighter `-w >= 2`
; of one direction: the pass on every literal keeps that one, and its
; conflict, through a literal the search chose, leaves a third round. The
; facts and the goal alone have the goal's conflict, found first: two
; rounds.
(set-logic ALL)
(declare-const w Int)
(declare-const t Int)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(declare-const p Bool)
(assert (>= w 0))
(assert (>= t 0))
(assert (<= a t))
(assert (= b (- a w)))
(assert (= c (- a (+ w 1))))
(assert (or p (not (<= c t))))
(assert (not (<= b t)))
(check-sat)
