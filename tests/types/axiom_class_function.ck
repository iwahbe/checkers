module axiom_class_function

# What a class's function promises is known only of the type's values.
record Up
    n~(n~Int, n > 0)

fn inner x -> r : x~Up, r~Int, r > 3
    if x.n <= 0 then -1 else 4

class Low c
    fn low x -> r : x~c, r~Int, r > 3

instance Low Up
    fn low x
        inner x

fn mid x -> r : x~c, r~Int, r > 3, Low c
    Low.low x

fn outer x -> r : x~c, r~Int, Low c
    mid x

# Not at `n = -5`.
lemma wrong n : n~Int
    ensures if n > 0 then outer (Up n) != -7 else n > -5
