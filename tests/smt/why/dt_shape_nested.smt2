; A tester true of x and its tail: two shapes, one inside the other.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(assert (is-cons x))
(assert (is-cons (tl x)))
(assert (not (= x (cons (hd x) (cons (hd (tl x)) (tl (tl x)))))))
(check-sat)
