module seq_default_patterns

# An instance taking `Seq`'s default `span`, which takes the sequence
# apart with `[]` and `x :: rest`: there, those patterns' `uncons` is the
# instance's own, and its recursion ends by `Seq.size`, guessed.
export record Ints
    items~List Int

instance Seq Ints
    type Elem = Int
    fn size w
        len_of w.items
    fn uncons w
        match w.items
            []        -> None
            x :: rest -> Some (x, Ints rest)

fn len_of xs -> r : xs~List Int, r~Nat
    match xs
        []        -> 0
        _ :: rest -> 1 + len_of rest

check Seq.span (\x -> x < 2) (Ints [1, 1, 3]) == (View (Ints [1, 1, 3]) 2, Ints [3])
