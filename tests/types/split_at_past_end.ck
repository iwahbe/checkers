module split_at_past_end

# `take n xs` needs `n` at most the length of `xs`: past what a call can
# show, E0450 at the call. `at_least` shows it.
fn first_three xs -> r : xs~List Int, r~List Int
    take 3 xs

fn first_three_checked xs -> r : xs~List Int, r~List Int
    if at_least 3 xs then take 3 xs else xs

lemma split_at_whole_list
    ensures split_at 2 [1, 2] == ([1, 2], [])
