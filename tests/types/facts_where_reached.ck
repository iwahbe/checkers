# What a type says of a value read in an arm, a branch or an operand holds
# there only.
module facts_where_reached

record Below high : high~Int
    x~(n~Int, n > -1, n < high)

fn first high b -> r : high~Int, b~Below high, r~Int, high > r
    b.x

# Each is false at `high = 0`, with no value of the refined type.

lemma nested high p : high~Int, p~Option (Below high)
    ensures match p
        Some (Below x) -> x != -7
        None           -> high > 0

lemma tuple high p : high~Int, p~Option (Int, (n~Int, n > -1, n < high))
    ensures match p
        Some (_, x) -> x != -7
        None        -> high > 0

lemma element high xs : high~Int, xs~Array (n~Int, n > -1, n < high)
    ensures if len xs > 0 then xs[0] != -7 else high > 0

lemma call high p : high~Int, p~Option (Below high)
    ensures match p
        Some b -> first high b < high
        None   -> high > 0

lemma operand high xs : high~Int, xs~Array (n~Int, n > -1, n < high)
    ensures (len xs == 0 or xs[0] != -7) and high > 0

lemma variable high : high~Int
    ensures high > 0 and forall x : x~(n~Int, n > -1, n < high), first high (Below x) < high

# Each holds where the value is read.

lemma in_arm high p : high~Int, p~Option (Below high)
    ensures match p
        Some (Below x) -> x >= 0 and high > 0
        None           -> True

lemma in_call high p : high~Int, p~Option (Below high)
    ensures match p
        Some b -> first high b >= 0 or high > 0
        None   -> True

lemma in_operand high xs : high~Int, xs~Array (n~Int, n > -1, n < high)
    ensures len xs == 0 or xs[0] >= 0 and high > 0

lemma after_forall high xs : high~Int, xs~Array (n~Int, n > -1, n < high), len xs > 0
    ensures (forall x : x~Int, x == x) and xs[0] >= 0
