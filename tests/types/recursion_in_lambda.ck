module recursion_in_lambda

enum Term
    Leaf
    Deeper u : u~Term

record Lower
    value~(Term -> Option Bool)

fn level fuel -> low : fuel~Nat, low~Lower
    if fuel == 0
        Lower (\_ -> None)
    else
        Lower (\t -> value (level (fuel - 1)) t)

fn value low t -> r : low~Lower, t~Term, r~Option Bool
    match t
        Leaf     -> Some False
        Deeper u -> low.value u

fn scan low ts -> r : low~Lower, ts~List Term, r~Option Bool
    match ts
        []        -> Some False
        t :: rest ->
            match value low t
                Some False -> scan low rest
                r          -> r

fn all_false fuel ts -> r : fuel~Nat, ts~List Term, r~Bool
    match ts
        []        -> True
        t :: rest -> value (level fuel) t == Some False and all_false fuel rest

lemma scan_level fuel ts : fuel~Nat, ts~List Term
    ensures (scan (level fuel) ts == Some False) == all_false fuel ts
    proof
        match ts
            []        -> auto
            t :: rest -> have scan_level fuel rest
