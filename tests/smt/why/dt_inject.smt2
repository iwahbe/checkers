; Equal applications of one constructor have equal fields.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const y (L Int))
(declare-const a Int)
(declare-const b Int)
(assert (= (cons a y) (cons b y)))
(assert (not (= a b)))
(check-sat)
