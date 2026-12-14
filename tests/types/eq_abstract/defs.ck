module eq_abstract.defs

# Abstract types: importers see no fields.

export abstract record Tagged a
    tag~Int
    item~a

instance Eq (Tagged a) : Eq a

export abstract record Plain
    n~Int

export fn tagged x -> t : x~a, t~Tagged a
    Tagged 0 x

export fn plain n -> p : n~Int, p~Plain
    Plain n

# Inside its module, an abstract type compares when its fields do.
fn plain_same p q -> r : p~Plain, q~Plain, r~Bool
    p == q

export abstract record Handler
    name~String
    f~Int -> Int

instance Eq Handler

export abstract record Holds a
    items~List a
    f~a -> Int

instance Eq (Holds a) : Eq a
