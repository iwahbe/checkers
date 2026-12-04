module seq_default_patterns

# An instance taking `Seq`'s default `len`, which takes the sequence apart
# with `[]` and `_ :: rest`: there, those patterns' `uncons` is the
# instance's own, and its recursion ends as `uncons` makes `size` smaller.
export record Ints
    items~List Int

instance Seq Ints
    type Elem = Int
    fn uncons w
        match w.items
            []        -> None
            x :: rest -> Some (x, Ints rest)

check Seq.len (Ints [1, 1, 3]) == 3
check Seq.len (Ints []) == 0
