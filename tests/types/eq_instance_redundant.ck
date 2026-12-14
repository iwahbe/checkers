module eq_instance_redundant

# An `instance Eq` for a type whose fields every module that sees it sees
# says nothing: `Eq` is found from the fields.

export record Point
    x~Int
    y~Int

instance Eq Point

export enum Shape
    Dot
    Line n : n~Int

instance Eq Shape

# Abstract: the instance is what importers see.
export abstract record Hidden
    n~Int

instance Eq Hidden
