module specialize_unbounded

# A known argument (`k`) that changes at every step of a recursion that
# ends on values known only at run time (`i`, `src`) isn't unrolled: that
# would need a copy for every length `src` can have. The step calls the
# function itself, a loop (SPEC §8.9).

fn walk k src i -> n : k~Nat, src~Bytes, i~Nat, i <= len src, n~Nat
    decreasing len src - i
    if i == len src then k else walk (k + 1) src (i + 1)

fn use src -> n : src~Bytes, n~Nat
    walk 0 src 0
