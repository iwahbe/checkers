module axiom_nested

# What a call in a function's body promises is known only at arguments the
# function could be called with, however deep in them a refinement is.
record Below high : high~Int
    x~(n~Int, n > -1, n < high)

fn inner high b -> r : high~Int, b~Below high, r~Int, r > 3
    if b.x >= 0 and high <= 0 then -1 else 4

fn outer high b -> r : high~Int, b~Below high, r~Int
    inner high b

# Not at `high = 0`.
lemma in_record high p : high~Int, p~Option (Below high)
    ensures match p
        Some b -> outer high b != -7
        None   -> high > 0

type Pos = n~Int, n > 0

# At least the list's length, since each element is at least 1.
fn total xs -> r : xs~List Pos, r~Int, r >= len xs
    match xs
        []        -> 0
        x :: rest -> x + total rest

# Not at `n = 0`.
lemma in_list n : n~Int
    ensures (if n > 0 then total [n] else 1) >= 1 and n > 0
