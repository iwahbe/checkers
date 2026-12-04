module seq_measure_own_instance

# A function recursing on the rest of a `::` on a type with a `Seq`
# instance of the program's own needs no `decreasing`: `Seq.size xs` is
# guessed, at the instance.
export record Ints
    items~List Int

instance Seq Ints
    type Elem = Int
    type Piece = List Int
    fn size w
        list_size w.items
    fn uncons w
        match w.items
            []        -> None
            x :: rest -> Some (x, Ints rest)
    fn span p w
        ([], w)

fn list_size xs -> r : xs~List Int, r~Nat
    match xs
        []        -> 0
        _ :: rest -> 1 + list_size rest

export fn count xs -> r : xs~Ints, r~Nat
    match xs
        []        -> 0
        _ :: rest -> 1 + count rest
