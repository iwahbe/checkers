module check_unproved

# A `check` runs only proved code: one reaching an obligation that isn't
# proved is set aside, and the obligation is reported.
fn by_measure n -> r : n~Nat, r~Nat
    decreasing n + 1 - 1
    if n == 0 then 0 else by_measure n

lemma by_measure_holds
    ensures by_measure 1 == 0

fn by_guess x -> r : x~Int, r~Int
    if x > 100 then 0 else by_guess (x - 1) + 1

lemma by_guess_holds
    ensures by_guess 0 == 0

# Through another function, too.
fn through n -> r : n~Nat, r~Nat
    by_measure n

lemma through_holds
    ensures through 1 == 0

# An obligation of the function's body.
fn first xs -> r : xs~List Int, r~Int
    match xs
        x :: _ -> x

lemma first_holds
    ensures first [] == 0

# The `check`'s own: a precondition.
fn head xs -> r : xs~List Int, xs != [], r~Int
    match xs
        x :: _ -> x

lemma head_holds
    ensures head [] == 0

# Proved: the `check` runs (and is false).
fn ends n -> r : n~Nat, r~Nat
    decreasing n
    if n == 0 then 0 else ends (n - 1)

lemma ends_holds
    ensures ends 3 == 1
