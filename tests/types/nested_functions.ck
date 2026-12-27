module nested_functions

enum Nest a
    End
    More head next : head~a, next~Nest (List a)

fn depth c -> r : c~Nest a, r~Nat
    match c
        End         -> 0
        More _ next -> 1 + depth next

fn height c -> r : c~Nest a, r~Nat
    match c
        End         -> 0
        More _ next -> height next + 1

lemma levels c : c~Nest Int
    ensures match c
        More _ (More _ n) -> depth c == 2 + depth n
        _                 -> depth c <= 1

lemma same c : c~Nest a
    ensures depth c == height c
    proof
        match c
            End         -> auto
            More _ next -> have same next

# The prover unfolds `depth` only as far in as the types it is asked about.
lemma unseen c : c~Nest Int, depth c == 2
    ensures height c == 2

lemma seen c : c~Nest Int, depth c == 2
    ensures height c == 2
    proof
        match c
            More _ (More _ _) -> auto
            _                 -> auto
