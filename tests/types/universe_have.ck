module universe_have

# What a `have` states is held to the levels of the code around it, though
# nothing of it runs.

record Any
    t~Type
    x~t

lemma same v : v~Any
    ensures v == v
    proof
        auto

fn by_have n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0
        v
    else
        have same (by_have (n - 1) (Any Any v))
        v
