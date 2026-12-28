module match_specification_dead

# An arm the facts rule out is W022 in a specification as in a body: each
# pair below is the same `match` in both.

enum G lo t : lo~Int, t~Type
    Above : t == (n~Int, n > lo)
    Other

fn by_types lo hi e -> r : lo~Int, hi~Int, lo < hi, e~G hi (n~Int, n > lo), r~Bool
    match e
        Above -> hi > lo
        Other -> hi > lo

lemma by_types_stated lo hi e : lo~Int, hi~Int, lo < hi, e~G hi (n~Int, n > lo)
    ensures match e
        Above -> hi > lo
        Other -> hi > lo

fn by_value xs -> r : xs~List Int, xs != [], r~Bool
    match xs
        x :: _ -> x == x
        []     -> False

lemma by_value_stated xs : xs~List Int, xs != []
    ensures match xs
        x :: _ -> x == x
        []     -> False

# Reached for one of its patterns: no warning.
fn some_path xs b -> r : xs~List Int, b~Bool, xs != [] or b, r~Bool
    match (xs, b)
        ([], _) | (_, False) -> xs == xs
        _                    -> b

lemma some_path_stated xs b : xs~List Int, b~Bool, xs != [] or b
    ensures match (xs, b)
        ([], _) | (_, False) -> xs == xs
        _                    -> b
