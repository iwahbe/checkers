# An exported `transparent` function's body may call private functions,
# shown with it; only its signature must name exported ones.
module exposed_transparent

fn helper x -> r : x~Int, r~Int
    x + 1

export transparent fn twice x -> r : x~Int, r~Int
    helper (helper x) - 1

lemma twice_calls_helper
    ensures twice 2 == 3
