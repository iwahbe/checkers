module proof_type_erased

# A proof is erased, and so are the arguments of the lemma: a `ghost` value
# may be one, and a resource isn't used by one.

import std.files (File)

lemma same f : f~File
    ensures f == f

lemma zero n : n~Nat
    ensures n + 0 == n

export fn ghosts n -> r : n~ghost Nat, r~Nat
    let p = zero n
    3

export fn drops f -> r : f~File, r~Nat
    let p = same f
    3
