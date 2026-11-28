module lambda_let_proved

# A lambda's definition is a fact to the prover wherever it is written:
# bound with `let` or applied in place, closed or using a local, called or
# stored in a record.

record Box
    get~Int -> Int
    size~Int

fn by_let n -> r : n~Int, r~Int
    let f = \x -> x + 1
    f n

fn by_let_local n m -> r : n~Int, m~Int, r~Int
    let f = \x -> x + m
    f n

fn inline_local n m -> r : n~Int, m~Int, r~Int
    (\x -> x + m) n

fn stored b -> r : b~Box, r~Box
    let f = \n -> n + 1
    Box f b.size

fn stored_local b m -> r : b~Box, m~Int, r~Box
    let f = \n -> n + m
    Box f b.size

lemma by_let_is n : n~Int
    ensures by_let n == n + 1

lemma by_let_local_is n m : n~Int, m~Int
    ensures by_let_local n m == n + m

lemma inline_local_is n m : n~Int, m~Int
    ensures inline_local n m == n + m

lemma stored_size b : b~Box
    ensures (stored b).size == b.size

lemma stored_get b n : b~Box, n~Int
    ensures (stored b).get n == n + 1

lemma stored_local_get b m n : b~Box, m~Int, n~Int
    ensures (stored_local b m).get n == n + m

# The definition is the lambda's, not anything else.
lemma by_let_local_wrong n m : n~Int, m~Int
    ensures by_let_local n m == n + 1
