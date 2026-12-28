module nested_values

enum Count n : n~Nat
    Stop
    Next x rest : x~Nat, rest~Count (n + 1), x <= n

# The invariant at each level, with that level's value.
fn known c -> r : c~Count 0, r~Bool, r
    match c
        Next x (Next y (Next z _)) -> x == 0 and y <= 1 and z <= 2
        _                          -> True

fn local m c -> r : m~Nat, c~Count m, r~Bool, r
    match c
        Next x (Next y (Next z _)) -> x <= m and y <= m + 1 and z <= m + 2
        _                          -> True

fn built u -> r : u~Unit, r~Count 0
    Next 0 (Next 1 Stop)

lemma given f : f~(Count 0 -> Bool), all: (forall c : c~Count 0, f c)
    ensures f (Next 0 (Next 1 Stop))
    proof
        have all (Next 0 (Next 1 Stop))
