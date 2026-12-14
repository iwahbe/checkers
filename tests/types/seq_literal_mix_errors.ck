module seq_literal_mix_errors

# A tuple or `()` on a string matched with sequence patterns is a type
# error at that pattern; a literal on a list, one at the literal.

fn tuple s -> n : s~String, n~Nat
    match s
        []     -> 0
        (a, b) -> 1
        _      -> 2

fn unit s -> n : s~String, n~Nat
    match s
        _ :: _ -> 0
        ()     -> 1
        _      -> 2

fn after_literal s -> n : s~String, n~Nat
    match s
        "abc"  -> 0
        []     -> 1
        (a, b) -> 2
        _      -> 3

fn list xs -> n : xs~List Char, n~Nat
    match xs
        []    -> 0
        "abc" -> 1
        _     -> 2
