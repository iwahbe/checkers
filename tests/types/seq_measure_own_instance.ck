module seq_measure_own_instance

# A function recursing on the rest of a `::` on a type with a `Seq`
# instance of the program's own needs no `decreasing`: `uncons` makes
# `size` smaller, which is guessed.
export record Ints
    items~List Int

instance Seq Ints
    type Elem = Int
    fn uncons w
        match w.items
            []        -> None
            x :: rest -> Some (x, Ints rest)

export fn count xs -> r : xs~Ints, r~Nat
    match xs
        []        -> 0
        _ :: rest -> 1 + count rest

lemma count_own_seq
    ensures count (Ints [4, 5, 6]) == 3
lemma seq_len_own_seq
    ensures Seq.len (Ints [4, 5, 6]) == 3
