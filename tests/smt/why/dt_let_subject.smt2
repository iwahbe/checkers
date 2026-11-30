; A tester of a let term: its shape, the let a leaf.
(set-logic ALL)
(declare-datatypes ((L 1)) ((par (T) ((nil) (cons (hd T) (tl (L T)))))))
(declare-const x (L Int))
(assert (is-cons (let ((z x)) z)))
(assert (not (= (let ((z x)) z) (cons (hd (let ((z x)) z)) (tl (let ((z x)) z))))))
(check-sat)
