# A lambda's call that has none of its parameters, reached only where a
# parameter meets a condition: its postcondition is known.
module lambda_call_guarded

fn positive n -> r : n~Int, r~Int, r > 0
    1

lemma guarded n f : n~Int, f~(Int -> Int), f == (\x -> if x > 3 then positive n else 2)
    ensures f 9 > 0
