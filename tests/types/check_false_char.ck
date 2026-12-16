module check_false_char

# A false `check` shows characters as characters, not as their codes.
lemma some
    ensures Some (c'😀', 4) == Some (c'a', 4)
lemma holds
    ensures [c'é', c'\n'] == []
lemma holds_holds
    ensures (c'\'', c'\\', c'\t', c'\u{1}', 7) == (c'a', c'b', c'c', c'd', 7)

fn first cs -> r : cs~List Char, r~Result String Char
    match cs
        c :: _ -> Ok c
        []     -> Err "empty"

lemma first_holds
    ensures first [c'é'] == first []
