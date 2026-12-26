# A test that runs past its timeout while its input is made, not in its
# body: no input is shown.
module making_input

fn slow n -> r : n~Nat, r~Nat
    match n
        0 -> 0
        1 -> 1
        _ -> slow (n - 1) + slow (n - 2)

test slow_refinement x -> ok : x~(n~Nat, slow (n + 60) > n), ok~Bool, ok
    True
