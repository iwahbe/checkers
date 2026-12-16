module value_eq_tuple

# A constraint `A == B` is a type equation only when its sides are types:
# comparing values with a tuple is a precondition, a postcondition or an
# invariant.
fn by_pre p -> n : p~(Int, Int), p == (1, 2), n~Int
    1

fn by_post -> r : r~(Int, Int), r == (1, 2)
    (1, 2)

lemma by_lemma p : p~(Int, Int), (1, 2) == p
    ensures p == (1, 2)

record ByInvariant
    p~(Int, Int), p == (0, 0)

# A tuple of types is still a type.
fn by_type t -> r : t~ghost Type, t == (Int, Bool), r~t
    (1, True)

lemma by_pre_holds
    ensures by_pre (1, 2) == 1
lemma by_post_holds
    ensures by_post == (1, 2)

fn wrong -> n : n~Int
    by_pre (2, 1)
