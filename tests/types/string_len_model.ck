# A counterexample to a precondition on a string's length is a string of
# the length the facts in scope give: the prover counts its characters, a
# definition Z3 evaluates on the string it picks.
module string_len_model

fn need s -> r : s~String, len s >= 3, r~String
    s

fn two s -> r : s~String, len s == 2, r~String
    need s
