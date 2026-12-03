# An instance's function can't be `partial`, and a lemma is a proof:
# neither may call a `partial` function, and E0302's `help:` doesn't suggest
# marking it `partial`.
module partial_in_member

partial fn spin n -> r : n~Int, r~Int
    spin n

class Step t
    fn step x -> r : x~t, r~t

instance Step Int
    fn step x
        spin x

lemma by_lemma n : n~Int
    ensures n == n
    proof
        have spin n == spin n
