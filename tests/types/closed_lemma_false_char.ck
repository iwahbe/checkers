module closed_lemma_false_char

# A false lemma shows characters as characters, not as their codes.
lemma emoji_in_option
    ensures Some (c'😀', 4) == Some (c'a', 4)
lemma escaped_chars_in_list
    ensures [c'é', c'\n'] == []
lemma escaped_chars_in_tuple
    ensures (c'\'', c'\\', c'\t', c'\u{1}', 7) == (c'a', c'b', c'c', c'd', 7)

fn first cs -> r : cs~List Char, r~Result String Char
    match cs
        c :: _ -> Ok c
        []     -> Err "empty"

lemma first_of_char_list
    ensures first [c'é'] == first []
