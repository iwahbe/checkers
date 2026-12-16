module seq_literal_mix

# Sequence patterns and literals in one `match`, in either order: the arms
# are tried in order, a literal compared with `==`, a sequence pattern by
# `Seq.uncons`.

fn empty_first s -> n : s~String, n~Nat
    match s
        []    -> 0
        "abc" -> 1
        _     -> 2

lemma empty_first_holds
    ensures empty_first "" == 0
lemma empty_first_2
    ensures empty_first "abc" == 1
lemma empty_first_3
    ensures empty_first "ab" == 2

fn literal_first s -> n : s~String, n~Nat
    match s
        "abc"  -> 1
        []     -> 0
        _ :: _ -> 2

lemma literal_first_holds
    ensures literal_first "abc" == 1
lemma literal_first_2
    ensures literal_first "" == 0
lemma literal_first_3
    ensures literal_first "x" == 2

# A literal after a sequence pattern that covers it isn't reached.
fn shadowed s -> n : s~String, n~Nat
    match s
        'a' :: _ -> 0
        "abc"    -> 1
        _        -> 2

lemma shadowed_holds
    ensures shadowed "abc" == 0
lemma shadowed_2
    ensures shadowed "b" == 2

# The empty literal and `[]` match the same value.
fn empty_literal s -> n : s~String, n~Nat
    match s
        ""     -> 0
        _ :: _ -> 1

lemma empty_literal_holds
    ensures empty_literal "" == 0
lemma empty_literal_2
    ensures empty_literal "a" == 1

# Literals in the rest a sequence pattern leaves.
fn in_rest s -> n : s~String, n~Nat
    match s
        'a' :: "bc" -> 1
        'a' :: []   -> 2
        _           -> 3

lemma in_rest_holds
    ensures in_rest "abc" == 1
lemma in_rest_2
    ensures in_rest "a" == 2
lemma in_rest_3
    ensures in_rest "abd" == 3

fn bytes b -> n : b~Bytes, n~Nat
    match b
        []      -> 0
        b"\x01" -> 1
        x :: _  -> 2 + x

lemma bytes_holds
    ensures bytes b"" == 0
lemma bytes_2
    ensures bytes b"\x01" == 1
lemma bytes_3
    ensures bytes b"\x05\x01" == 7
