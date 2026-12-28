module drop_then_take

# `drop n xs` leaves `Seq.len xs - n` elements: after `at_least 3 xs`,
# taking one from what `drop 2` leaves needs nothing more.
fn third xs -> r : xs~List Int, r~List Int
    if at_least 3 xs then take 1 (drop 2 xs) else []

# The same of any sequence, through `split_at`.
fn second_piece xs -> r : Seq s, xs~s, r~Seq.Piece s
    if at_least 4 xs
        let (_, rest) = split_at 2 xs
        take 2 rest
    else
        take 0 xs

lemma third_of_three
    ensures third [5, 6, 7] == [7]
lemma third_of_two_empty
    ensures third [5, 6] == []
