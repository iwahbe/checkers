; A selector at its own constructor: (hd (cons a y)) is a.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(declare-const y (L Int))
(declare-const a Int)
(assert (= x (cons a y)))
(assert (not (= (hd x) a)))
(check-sat)
