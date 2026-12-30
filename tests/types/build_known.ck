module build_known

# Building is matching's inverse, at any instance.

fn same x xs -> r : Build s, x~Seq.Elem s, xs~s, r~s, r == xs
    match x :: xs
        _ :: ys -> ys

fn head x xs -> r : x~U8, xs~Bytes, r~U8, r == x
    match x :: xs
        y :: _ -> y
