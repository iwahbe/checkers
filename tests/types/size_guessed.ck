# A size counts what elements hold too, so it is a measure that isn't
# written for a list of what is left to do.
module size_guessed

enum Rose
    Leaf
    Branch xs : xs~List Rose

# The list gets longer, but holds less.
fn count todo -> n : todo~List Rose, n~Nat
    match todo
        []                -> 0
        Leaf :: rest      -> 1 + count rest
        Branch xs :: rest -> 1 + count (xs ++ rest)

# The list holds more, but is shorter: by its `len`.
fn squash xs -> r : xs~List (List a), r~List a
    match xs
        []             -> []
        x :: []        -> x
        x :: y :: rest -> squash ((x ++ y ++ x) :: rest)

# As many parts, and a smaller number.
record Countdown
    left~Nat

fn run c -> r : c~Countdown, r~Nat
    if c.left > 0 then run (Countdown (c.left - 1)) else 0
