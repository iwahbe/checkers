module type_condition_after_class

record R s n : s~Type, Ord s, n~Nat
    x~s

fn fine r -> x : r~R Int 1, x~Int
    r.x

fn negative r -> x : r~R Int (-1), x~Int
    r.x
