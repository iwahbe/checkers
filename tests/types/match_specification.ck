module match_specification

# A `match` in a specification follows the rules of one in a body: each pair
# below is the same `match` in both.

enum G lo t : lo~Int, t~Type
    Above : t == (n~Int, n > lo)
    Other

# The facts say that the types differ.
fn by_types lo hi e -> r : lo~Int, hi~Int, lo < hi, e~G hi (n~Int, n > lo), r~Bool
    match e
        Other -> hi > lo

lemma by_types_stated lo hi e : lo~Int, hi~Int, lo < hi, e~G hi (n~Int, n > lo)
    ensures match e
        Other -> hi > lo

# Nothing does: E0240 for both.
fn by_types_unknown lo hi e -> r : lo~Int, hi~Int, e~G hi (n~Int, n > lo), r~Bool
    match e
        Other -> lo == lo

lemma by_types_unknown_stated lo hi e : lo~Int, hi~Int, e~G hi (n~Int, n > lo)
    ensures match e
        Other -> lo == lo

# The facts say which value it is.
fn by_value xs -> r : xs~List Int, xs != [], r~Bool
    match xs
        x :: _ -> x == x

lemma by_value_stated xs : xs~List Int, xs != []
    ensures match xs
        x :: _ -> x == x

# Nothing does: E0240 for both.
fn by_value_unknown xs -> r : xs~List Int, r~Bool
    match xs
        x :: _ -> x == x

lemma by_value_unknown_stated xs : xs~List Int
    ensures match xs
        x :: _ -> x == x
