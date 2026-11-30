; A false tester gives no shape: x may be nil.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(assert (not (is-cons x)))
(assert (not (= x (cons (hd x) (tl x)))))
(check-sat)
