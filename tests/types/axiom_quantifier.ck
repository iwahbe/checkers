module axiom_quantifier

# What a hypothesis says of every `Below high` isn't known of what is below
# more.
record Below high : high~Int
    x~(n~Int, n > -1, n < high)

# Not where `g high` is 0.
lemma wrong high g : high~Int, g~(Int -> Int), p: forall b : b~Below high, g b.x > 3
    ensures forall b : b~Below (high + 5), g b.x > 3
