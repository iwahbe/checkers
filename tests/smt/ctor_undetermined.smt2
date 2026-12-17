(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((Nil) (Cons (hd T) (tl (L T)))))))
(assert (not (= Nil Nil)))
(check-sat)
