# A number literal joined with a class's type takes that type, so it must
# be a number: the join of a value of unknown type and `t` is `t`.
module join_literal_unknown

fn by_if xs c -> r : Seq s, Eq (Seq.Elem s), xs~s, c~Bool, r~Bool
    match xs
        []     -> False
        x :: _ -> (if c then x else 1) == x
