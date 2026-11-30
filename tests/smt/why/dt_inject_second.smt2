; Injectivity at the second field.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const y (L Int))
(declare-const z (L Int))
(declare-const a Int)
(assert (= (cons a y) (cons a z)))
(assert (not (= y z)))
(check-sat)
