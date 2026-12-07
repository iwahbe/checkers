module let_value_lazy

# The type checker computes a `let`'s value only where a type needs it: a
# `match`, an `if`, `==` or a tuple's component on a call leaves the call
# to compute. Here no type needs `walk 1000000`, so its steps are left for
# `Tag (inc 2)`, which needs them to be `Tag 3`.

fn walk n -> r : n~Nat, r~Nat
    if n == 0 then 0 else walk (n - 1)

fn inc n -> r : n~Nat, r~Nat
    n + 1

enum Tag n : n~Nat
    Mk

fn tag n -> r : n~Nat, r~Tag (inc n)
    Mk

fn by_if u -> r : u~Unit, r~Tag 3
    let steps = walk 1000000
    let _ = if steps == 0 then 1 else 2
    tag 2

fn by_match u -> r : u~Unit, r~Tag 3
    let _ = match walk 1000000
        0 -> 1
        _ -> 2
    tag 2

fn by_tuple u -> r : u~Unit, r~Tag 3
    let (a, b) = (1, walk 1000000)
    let _ = if a == 0 then 1 else 2
    tag 2
