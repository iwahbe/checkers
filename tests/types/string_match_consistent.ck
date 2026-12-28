# Facts about a string's first character and the rest hold together: nothing
# false follows from a string having two characters.
module string_match_consistent

lemma two s : s~String, len s == 2
    ensures False
    proof
        match s
            _ :: _ -> auto
            []     -> auto
