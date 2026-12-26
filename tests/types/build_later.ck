module build_later

# A sequence no type is expected of waits: what it is used with decides its
# type, and it is a `List` where nothing does.

fn returned -> r : r~Bytes
    let xs = [1, 2]
    xs

fn appended xs -> r : xs~Bytes, r~Bytes
    let ys = 0 :: []
    ys ++ xs

fn compared s -> r : s~String, r~Bool
    let cs = [c'a']
    cs == s

fn undecided -> n : n~Nat
    let xs = [1, 2]
    len xs

fn matched -> n : n~Int
    let xs = [1, 2]
    match xs
        Nil      -> 0
        Cons x _ -> x

# Decided by its last part.
lemma by_rest p ys : p~Option (List Int, Int), ys~List Int, p == Some (1 :: 2 :: ys, 0)
    ensures p != Some (ys, 0)
    proof
        auto

# Decided as an array, so it can't be a list too.
fn both -> r : r~(Bytes, List Int)
    let xs = [1, 2]
    (xs, xs)

fn indexed -> n : n~Int
    let xs = [1, 2]
    xs[0]
