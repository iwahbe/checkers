module seq_literal_mix

# Sequence patterns and literals in one `match`, in either order: the arms
# are tried in order, a literal compared with `==`, a sequence pattern by
# `Seq.uncons`.

fn empty_first s -> n : s~String, n~Nat
    match s
        []    -> 0
        "abc" -> 1
        _     -> 2

check empty_first "" == 0
check empty_first "abc" == 1
check empty_first "ab" == 2

fn literal_first s -> n : s~String, n~Nat
    match s
        "abc"  -> 1
        []     -> 0
        _ :: _ -> 2

check literal_first "abc" == 1
check literal_first "" == 0
check literal_first "x" == 2

# A literal after a sequence pattern that covers it isn't reached.
fn shadowed s -> n : s~String, n~Nat
    match s
        'a' :: _ -> 0
        "abc"    -> 1
        _        -> 2

check shadowed "abc" == 0
check shadowed "b" == 2

# The empty literal and `[]` match the same value.
fn empty_literal s -> n : s~String, n~Nat
    match s
        ""     -> 0
        _ :: _ -> 1

check empty_literal "" == 0
check empty_literal "a" == 1

# Literals in the rest a sequence pattern leaves.
fn in_rest s -> n : s~String, n~Nat
    match s
        'a' :: "bc" -> 1
        'a' :: []   -> 2
        _           -> 3

check in_rest "abc" == 1
check in_rest "a" == 2
check in_rest "abd" == 3

fn bytes b -> n : b~Bytes, n~Nat
    match b
        []      -> 0
        b"\x01" -> 1
        x :: _  -> 2 + x

check bytes b"" == 0
check bytes b"\x01" == 1
check bytes b"\x05\x01" == 7
