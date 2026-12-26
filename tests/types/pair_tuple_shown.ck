module pair_tuple_shown

# A `Pair` type is shown as the tuple it is, however it was written.

fn take p -> n : p~Pair Int (Pair Bool String), n~Int
    p.first

fn wrong -> n : n~Int
    take (1, 2, "a")

fn wrong_nested -> p : p~(Int, (Bool, String))
    Pair 1 (Pair True 2)
