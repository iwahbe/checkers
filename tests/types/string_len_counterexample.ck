# A failed precondition on a string's length in characters has a
# counterexample: a model of the query whose string's length is defined by
# recursion on its bytes, checked against every byte being at most 255.
module string_len_counterexample

fn need s -> r : s~String, len s >= 3, r~String
    s

fn by_call s -> r : s~String, r~String
    need s

fn by_take s -> r : s~String, r~String
    take 3 s
