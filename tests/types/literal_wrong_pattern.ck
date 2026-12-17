module literal_wrong_pattern

# A pattern of another type among literals: one error at it, naming
# both types.

fn tuple s -> n : s~String, n~Nat
    match s
        "abc"  -> 0
        (a, b) -> 1
        _      -> 2

fn unit k -> n : k~Nat, n~Nat
    match k
        0  -> 0
        () -> 1
        _  -> 2

fn con k -> n : k~Nat, n~Nat
    match k
        0      -> 0
        Some _ -> 1
        _      -> 2

fn list k -> n : k~Nat, n~Nat
    match k
        0  -> 0
        [] -> 1
        _  -> 2

fn uncovered s -> n : s~String, n~Nat
    match s
        "abc"  -> 0
        (a, b) -> 1
