module axiom_function_parameter

# What a call promises of a function is known only of functions of the
# parameter's type, and what a function's type promises, only at values it
# takes.
fn inner n f -> r : n~Int, f~(Int -> (r~Nat, r <= n)), r~Int, r > 3
    if f 0 >= 0 and n < 0 then -1 else 4

fn outer n f -> r : n~Int, f~(Int -> (r~Nat, r <= n)), r~Int
    inner n f

# Not at `n = -1`.
lemma of_the_function n p : n~Int, p~Option (Int -> (r~Nat, r <= n))
    ensures match p
        Some f -> outer n f != -7
        None   -> n >= 0

record Below high : high~Int
    x~(n~Int, n > -1, n < high)

# Not at `high = 0`, `x = 0`: no function has this type at a `high` above 0.
lemma at_its_values high f x : high~Int, f~(b~Below high -> (r~Int, r > 3, r < 1)), x~Int
    ensures if x >= 0 and x < high then f (Below x) != -7 else high > 0 or x < 0
