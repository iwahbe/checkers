# Cutting no elements off any sequence leaves the sequence itself.
module split_at_none

fn none xs -> r : Seq s, xs~s, r~s, r == xs
    drop 0 xs
