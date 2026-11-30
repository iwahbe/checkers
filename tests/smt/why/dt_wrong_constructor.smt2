; A selector at another constructor's value: no step, and nothing follows.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(declare-const a Int)
(assert (= x (as nil (L Int))))
(assert (= (hd x) a))
(assert (not false))
(check-sat)
