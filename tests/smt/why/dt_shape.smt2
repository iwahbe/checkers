; A true tester gives the value's shape.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(assert (is-cons x))
(assert (not (= x (cons (hd x) (tl x)))))
(check-sat)
