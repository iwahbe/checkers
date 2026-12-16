module closed_lemma_unproved

# A closed lemma runs only proved code: one reaching an obligation that isn't
# proved is set aside, and the obligation is reported.
fn by_measure n -> r : n~Nat, r~Nat
    decreasing n + 1 - 1
    if n == 0 then 0 else by_measure n

lemma by_measure_unproved
    ensures by_measure 1 == 0

fn by_guess x -> r : x~Int, r~Int
    if x > 100 then 0 else by_guess (x - 1) + 1

lemma by_guess_unproved
    ensures by_guess 0 == 0

# Through another function, too.
fn through n -> r : n~Nat, r~Nat
    by_measure n

lemma through_unproved_callee
    ensures through 1 == 0

# An obligation of the function's body.
fn first xs -> r : xs~List Int, r~Int
    match xs
        x :: _ -> x

lemma first_unmatched_case
    ensures first [] == 0

# The lemma's own: a precondition.
fn head xs -> r : xs~List Int, xs != [], r~Int
    match xs
        x :: _ -> x

lemma head_precondition_fails
    ensures head [] == 0

# Proved: the lemma runs (and is false).
fn ends n -> r : n~Nat, r~Nat
    decreasing n
    if n == 0 then 0 else ends (n - 1)

lemma ends_is_false
    ensures ends 3 == 1
