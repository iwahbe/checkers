module pattern_deeper_facts

# A value a pattern names has what its type says, however deep it is in
# the value matched: deeper than the value's own type (a list's second
# element), and inside a function's result.

lemma by_nested xs : xs~List Nat
    ensures match xs
        []        -> True
        _ :: rest -> match rest
            []     -> True
            y :: _ -> y >= 0

lemma by_one_pattern xs : xs~List Nat
    ensures match xs
        _ :: _ :: _ :: z :: _ -> z >= 0
        _                     -> True

enum Stream
    Next k : k~(Int -> Stream)
    Stop n : n~Nat

lemma by_result s : s~Stream
    ensures match s
        Next k -> match k 1
            Stop m -> m >= 0
            Next _ -> True
        Stop _ -> True
