; By a term, not a numeral: `div` and `mod` stay opaque, so this is not
; proved (Z3 proves it).
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(assert (> y 0))
(assert (not (>= (mod x y) 0)))
(check-sat)
