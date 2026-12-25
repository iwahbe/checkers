module type_eq_refinement_inconsistent

# Two equations whose refinements hold of different values contradict each
# other as two of different shapes do.

fn never t -> r : t~ghost Type, t == Nat, t == Int, r~Nat
    0

fn never_together t lo hi -> r : t~ghost Type, lo~Int, hi~Int, lo < hi, t == (n~Int, n > lo), t == (n~Int, n > hi), r~Int
    lo + hi

fn sometimes t lo hi -> r : t~ghost Type, lo~Int, hi~Int, t == (n~Int, n > lo), t == (n~Int, n > hi), r~Int, r == lo
    hi

fn always t -> r : t~ghost Type, t == (n~Int, n > 0), t == (n~Int, n >= 1), r~Nat
    0
