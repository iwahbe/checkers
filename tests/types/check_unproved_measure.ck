module check_unproved_measure

# A `check` runs only functions known to end: one whose measure isn't
# proved is set aside, and the measure is reported.
fn by_measure n -> r : n~Nat, r~Nat
    decreasing n + 1 - 1
    if n == 0 then 0 else by_measure n

check by_measure 1 == 0

fn by_guess x -> r : x~Int, r~Int
    if x > 100 then 0 else by_guess (x - 1) + 1

check by_guess 0 == 0

# Through another function, too.
fn through n -> r : n~Nat, r~Nat
    by_measure n

check through 1 == 0

# A proved measure: the `check` runs (and is false).
fn ends n -> r : n~Nat, r~Nat
    decreasing n
    if n == 0 then 0 else ends (n - 1)

check ends 3 == 1
