module record_through_type.shapes

export record Point
    x~Nat

export record Size
    w~Nat

# An enum with a constructor of its own name.
export enum Rose
    Rose n : n~Nat
    Bud
