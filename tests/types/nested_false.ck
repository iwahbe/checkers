module nested_false

enum Nest a
    End
    More head next : head~a, next~Nest (List a)

enum Count n : n~Nat
    Stop
    Next x rest : x~Nat, rest~Count (n + 1), x <= n

fn depth c -> r : c~Nest a, r~Nat
    match c
        End         -> 0
        More _ next -> 1 + depth next

lemma depths c : c~Nest Int
    ensures depth c <= 3

lemma second c : c~Nest Nat
    ensures match c
        More _ (More (Cons y _) _) -> y >= 1
        _                          -> True

lemma bound c : c~Count 0
    ensures match c
        Next _ (Next y _) -> y <= 0
        _                 -> True

fn outside u -> r : u~Unit, r~Count 0
    Next 0 (Next 2 Stop)
