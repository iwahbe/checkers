# `Applicative`'s laws, used at a type parameter, and `traverse` at
# `Result e` and `Option`, proved from what it gives at each element.
module applicative

fn ok x -> r : x~Int, r~Result String Int
    Ok x

fn positive x -> r : x~Int, r~Option Int
    if x > 0 then Some x else None

# Every element `Ok`: the whole list.
lemma all_ok xs : xs~List Int
    ensures traverse ok xs == Ok xs
    proof
        have traverse_result ok xs
        match xs
            []        -> auto
            _ :: rest -> have all_ok rest

# A `None` anywhere: `None`.
lemma one_none xs ys : xs~List Int, ys~List Int
    ensures traverse positive (xs ++ (0 :: ys)) == None
    proof
        have traverse_option positive (xs ++ (0 :: ys))
        match xs
            []        -> auto
            _ :: rest -> have one_none rest ys

# A computation that does nothing, first, at any applicative.
lemma pure_first fb : Applicative m, fb~m Int
    ensures map2 (\_ y -> y) (pure 0) fb == fb
    proof
        have Applicative.map2_pure_left (\_ y -> y) 0 fb
        have Functor.fmap_id fb

# Not so: a `None` stops it.
lemma wrong xs : xs~List Int
    ensures traverse positive (0 :: xs) == Some xs
