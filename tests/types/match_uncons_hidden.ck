module match_uncons_hidden

# A pattern's `None` is the matched type's, though the module's own `None`
# hides `Option`'s: W011.

enum Slot
    None

fn by_uncons xs -> n : xs~List Slot, n~Nat
    match Seq.uncons xs
        None           -> 0
        Some (_, rest) -> 1 + by_uncons rest
