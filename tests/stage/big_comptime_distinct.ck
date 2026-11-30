module big_comptime_distinct

# `Some 0` and `Some (2^68 + 2^63)`: different compile-time arguments, two
# generated functions.
fn wrap n -> o : n~Int, o~Option Int
    if n < 0 then None else Some n

fn total c xs -> n : c~comptime (Option Int), xs~List Int, n~Int
    match xs
        []        -> 0
        x :: rest ->
            match c
                Some k -> k + total c rest
                None   -> total c rest

fn zeros xs -> n : xs~List Int, n~Int
    total (wrap 0) xs

fn bigs xs -> n : xs~List Int, n~Int
    total (wrap 304371277216207601664) xs
