; Satisfiable: a true tester alone.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(assert (is-cons x))
(assert (not false))
(check-sat)
