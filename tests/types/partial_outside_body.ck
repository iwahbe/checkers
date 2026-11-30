# Only a `partial` function's code may use a `partial` function (E0302):
# not a signature, of a total or a `partial` function; not a type; not a
# proof, a `have` or a `ghost` argument; not a constant's value, called or
# as a function value.
module partial_outside_body

partial fn spin n -> r : n~Int, r~Int
    spin n

fn by_pre n -> r : n~Int, spin n == 0, r~Int
    n

partial fn by_post n -> r : n~Int, r~Int, r == spin n
    spin n

fn by_type x -> r : x~(n~Int, spin n == 0), r~Int
    x

type Spun = n~Int, spin n == 0

lemma by_lemma n : n~Int
    ensures spin n == 0

partial fn by_have n -> r : n~Int, r~Int
    have spin n == 0
    spin n

fn keep g x -> r : g~ghost Int, x~Int, r~Int
    x

partial fn by_ghost n -> r : n~Int, r~Int
    keep (spin n) n

let BY_CALL = spin 0

record Table
    f~(Int -> Int)

let BY_VALUE = Table spin
