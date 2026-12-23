module nested_computed

enum Tower n : n~Nat
    Top
    Floor up : up~(if n == 0 then Unit else Tower (n + 1))

fn above n -> t : n~Nat, t~Type
    if n == 0 then (x~Int, x >= 0) else (x~Int, x < 0)

enum Steps n : n~Nat
    Done
    Step x rest : x~above n, rest~Steps (n + 1)

lemma tower t : t~Tower 0
    ensures t == t

lemma whole s : s~Steps 0
    ensures s == s

fn first s -> r : s~Steps 0, r~(Pair Int (Steps 1)), r.first >= 0
    match s
        Step x rest -> (x, rest)
        Done        -> (0, Done)

fn second s -> r : s~Steps 0, r~(Pair Int (Steps 2)), r.first <= 0
    match s
        Step _ (Step y rest) -> (y, rest)
        Step _ Done          -> (0, Done)
        Done                 -> (0, Done)

fn second_bad s -> r : s~Steps 0, r~(Pair Int (Steps 2)), r.first >= 0
    match s
        Step _ (Step y rest) -> (y, rest)
        Step _ Done          -> (0, Done)
        Done                 -> (0, Done)
