module type_clause_seq_instance_dict

# A transparent generic function called at an instance for a type with a
# class clause in its header: the dictionary it is given is built from the
# implied clause's, a value of the lemma (`by_walk`) or a parameter of a
# definition the prover unfolds (`twice`).

export transparent fn walk xs -> n : Seq s, xs~s, n~Nat
    match xs
        []        -> 0
        _ :: rest -> 1 + walk rest

export record Count a : Ord a
    x~a
    n~Nat

instance Seq (Count a)
    type Elem = a
    fn uncons c
        if c.n == 0 then None else Some (c.x, Count c.x (c.n - 1))

lemma by_walk c : c~Count a
    ensures walk c == match c
        []        -> 0
        _ :: rest -> 1 + walk rest
    proof
        auto

export transparent fn twice c -> n : c~Count a, n~Nat
    walk c + walk c

lemma in_body c : c~Count a
    ensures twice c == 2 * walk c
    proof
        auto
