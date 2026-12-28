module axiom_string_rest

# What taking a string's first character promises of the rest, one character
# fewer, isn't known of bytes that aren't UTF-8: some hold no character.
fn tail s -> r : s~String, r~String
    match s
        _ :: rest -> rest
        []        -> s

lemma by_match s : s~String, len s == 2
    ensures False
    proof
        match s
            _ :: rest -> auto
            []        -> auto

lemma by_call s : s~String, len s == 2
    ensures len (tail s) == 0

# It is known of a string.
lemma one_fewer s : s~String, len s == 2
    ensures len (tail s) == 1
