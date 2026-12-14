; A chain of named values, each using the one before, as `ckc` writes a
; chain of `let`s: each name has its own equation, so `c` is `n + 3`.
(set-logic ALL)
(declare-const n Int)
(define-fun a () Int (+ n 1))
(define-fun b () Int (+ a 1))
(define-fun c () Int (+ b 1))
(assert (not (= c (+ n 3))))
(check-sat)
