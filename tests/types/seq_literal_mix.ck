module seq_literal_mix

# Sequence patterns and literals in one `match`, in either order: the arms
# are tried in order, a literal compared with `==`, a sequence pattern by
# `Seq.uncons`.

fn empty_first s -> n : s~String, n~Nat
    match s
        []    -> 0
        "abc" -> 1
        _     -> 2

lemma empty_first_empty
    ensures empty_first "" == 0
lemma empty_first_literal
    ensures empty_first "abc" == 1
lemma empty_first_other
    ensures empty_first "ab" == 2

fn literal_first s -> n : s~String, n~Nat
    match s
        "abc"  -> 1
        []     -> 0
        _ :: _ -> 2

lemma literal_first_literal
    ensures literal_first "abc" == 1
lemma literal_first_empty
    ensures literal_first "" == 0
lemma literal_first_other
    ensures literal_first "x" == 2

# A literal after a sequence pattern that covers it isn't reached.
fn shadowed s -> n : s~String, n~Nat
    match s
        'a' :: _ -> 0
        "abc"    -> 1
        _        -> 2

lemma shadowed_literal_unreached
    ensures shadowed "abc" == 0
lemma shadowed_other
    ensures shadowed "b" == 2

# The empty literal and `[]` match the same value.
fn empty_literal s -> n : s~String, n~Nat
    match s
        ""     -> 0
        _ :: _ -> 1

lemma empty_literal_empty
    ensures empty_literal "" == 0
lemma empty_literal_other
    ensures empty_literal "a" == 1

# Literals in the rest a sequence pattern leaves.
fn in_rest s -> n : s~String, n~Nat
    match s
        'a' :: "bc" -> 1
        'a' :: []   -> 2
        _           -> 3

lemma in_rest_literal
    ensures in_rest "abc" == 1
lemma in_rest_short
    ensures in_rest "a" == 2
lemma in_rest_other
    ensures in_rest "abd" == 3

fn bytes b -> n : b~Bytes, n~Nat
    match b
        []      -> 0
        b"\x01" -> 1
        x :: _  -> 2 + x

lemma bytes_empty
    ensures bytes b"" == 0
lemma bytes_one
    ensures bytes b"\x01" == 1
lemma bytes_two
    ensures bytes b"\x05\x01" == 7
