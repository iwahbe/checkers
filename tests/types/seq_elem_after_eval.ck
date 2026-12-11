module seq_elem_after_eval

# A class's type at a known instance is the instance's however much the
# type checker computed before: `let steps` is computed at compile time,
# as far as its steps go, and `Seq.Elem (List Int)` is still `Int` after.

fn to_list xs -> r : Seq s, xs~s, r~List (Seq.Elem s)
    match xs
        []        -> []
        x :: rest -> x :: to_list rest

fn walk n xs -> r : n~Nat, xs~List Int, r~Nat
    if n == 0 then 0 else walk (n - 1) xs

fn by_let u -> r : u~Unit, r~Nat
    let steps = walk 1000000 (to_list [1])
    let _ = if steps == 0 then 1 else 2
    walk 0 []
