# `do` blocks at the standard library's monads, a type variable's, and with
# patterns, `let`s, a nested block; the prover sees `bind`'s cases and the
# refinements of what a line binds.
module do_blocks

import std.collection.list

fn digit c -> r : c~Int, r~Result String (n~Int, n < 10)
    if c < 10 then Ok c else Err "big"

# Each line's refinement reaches the postcondition.
fn sum2 a b -> r : a~Int, b~Int, r~Result String Int,
                   match r
                       Ok n  -> n < 20
                       Err _ -> True
    do
        x <- digit a
        y <- digit b
        let z = x + y
        pure z

lemma sum2_small_digits
    ensures sum2 1 2 == Ok 3
lemma sum2_big_digit
    ensures sum2 1 12 == Err "big"

fn half n -> r : n~Int, r~Option Int
    if n % 2 == 0 then Some (n / 2) else None

fn quarter n -> r : n~Int, r~Option Int
    do
        h <- half n
        half h

lemma quarter_divisible
    ensures quarter 8 == Some 2
lemma quarter_odd_half
    ensures quarter 6 == None

fn pairs -> r : r~List (Int, Int)
    do
        x <- [1, 2]
        y <- [10, 20]
        pure (x, y)

lemma pairs_all_combinations
    ensures pairs == [(1, 10), (1, 20), (2, 10), (2, 20)]

# Any monad.
fn twice mx -> r : Monad m, mx~m Int, r~m Int
    do
        x <- mx
        y <- mx
        pure (x + y)

lemma twice_option
    ensures twice (Some 2) == Some 4
lemma twice_list
    ensures twice [1, 2] == [2, 3, 3, 4]

fn split n -> r : n~Int, r~Option (Int, Int)
    if n > 0 then Some (n, n + 1) else None

# A pattern, a `let` with a block, a nested `do`, a line thrown away.
fn by_pattern n -> r : n~Int, r~Option (Option Int)
    do
        (a, b) <- split n
        half a
        let c =
            let d = a * 2
            d + b
        pure $ do
            (_, e) <- split c
            pure e

lemma by_pattern_positive
    ensures by_pattern 2 == Some (Some 8)
lemma by_pattern_odd_half
    ensures by_pattern 3 == None

fn in_lambda xs -> r : xs~List Int, r~List (Option Int)
    let f = \n -> do
        (a, _) <- split n
        pure a
    list.map f xs

lemma in_lambda_maps
    ensures in_lambda [1, 0] == [Some 1, None]

# A line that stops the block decides the result.
fn walk xs -> r : xs~List Int, r~Result Int Unit
    match xs
        []        -> Ok ()
        _ :: rest -> walk rest

fn by_do xs -> r : xs~List Int, r~Result Int Unit
    do
        walk xs
        Ok ()

lemma walked xs : xs~List Int, by_do xs == Ok ()
    ensures walk xs == Ok ()

# `Functor (Result e)` maps the value; an error stays as it is.
fn bumped r -> s : r~Result String Int, s~Result String Int
    fmap (\x -> x + 1) r

lemma bumped_maps_ok
    ensures bumped (Ok 1) == Ok 2
lemma bumped_keeps_err
    ensures bumped (Err "no") == Err "no"
