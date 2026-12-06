# A failed precondition on a string's length in characters has a
# counterexample. Z3 gives up on the full query (the axioms of a string's
# length), and the counterexample of the query without them is checked
# against every byte being at most 255 in that query, not the full one.
module string_len_counterexample

fn need s -> r : s~String, len s >= 3, r~String
    s

fn by_call s -> r : s~String, r~String
    need s

fn by_take s -> r : s~String, r~String
    take 3 s
