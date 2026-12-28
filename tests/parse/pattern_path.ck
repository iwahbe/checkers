# A pattern's constructor is written alone, not through its type or module.
module pattern_path

fn walk x -> n : x~Option Shape, n~Nat
    match x
        Some (Shape.Circle r)     -> r
        Option.Some (s.Shape.Dot) -> 1
        None                      -> 0
