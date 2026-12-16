module take_length

# `take n xs` is a piece of `n` elements, at every instance: after
# `at_least 2 xs`, the piece has 2.
fn two_of_list xs -> r : xs~List Int, at_least 2 xs, r~List Int, Seq.len r == 2
    take 2 xs

fn two_of_array xs -> r : xs~Array Int, at_least 2 xs, r~Array Int, len r == 2
    take 2 xs

fn two_of_string s -> r : s~String, at_least 2 s, r~String, len r == 2
    take 2 s

fn two_of_view v -> r : v~View String, at_least 2 v, r~View String, Seq.len r == 2
    take 2 v

# Of any sequence, through `split_at`: its piece and its rest.
fn pieces xs -> r : Seq s, xs~s, at_least 3 xs, r~Bool, r
    let (piece, rest) = split_at 2 xs
    Seq.len piece == 2 and Seq.len rest + 2 == Seq.len xs

lemma two_of_list_prefix
    ensures two_of_list [1, 2, 3] == [1, 2]
lemma two_of_string_prefix
    ensures two_of_string "a€b" == "a€"
