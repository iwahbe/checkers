module axiom_given_function

# What a function given to a generic one promises is known only at values it
# takes: the generic function's type parameter doesn't say which.
type Pos = n~Int, n > 0

fn same x -> r : x~Pos, r~Pos
    x

fn at f x -> y : f~(a -> b), x~a, y~b
    f x

# Not at `n = 0`.
lemma called n : n~Int
    ensures (if n > 0 then at same n else n) == n and n > 0

fn at_positive f x -> y : f~(a -> Pos), x~a, y~Pos
    f x

# Not at `n = 0`.
lemma by_its_type n : n~Int
    ensures (if n > 0 then at_positive same n else n) == n and n > 0
