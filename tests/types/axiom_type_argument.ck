module axiom_type_argument

# What a generic function gives at a refined type is known only at its values.
type Pos = n~Int, n > 0

fn first_or d xs -> y : d~a, xs~List a, y~a
    match xs
        []     -> d
        x :: _ -> x

fn positive d xs -> y : d~Pos, xs~List Pos, y~Pos
    first_or d xs

# Not at `n = 0`.
lemma wrong n : n~Int
    ensures (if n > 0 then positive n [] else n) == n and n > 0
