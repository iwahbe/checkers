# Shapes, and how to measure them.
module shape

# Twice `n`.
internal fn twice n -> m : n~Nat, m~Nat,
                           m == n + n
    n + n

# A circle's radius.
export record Radius
    # Its length.
    r~Nat

internal fn hidden n -> m : n~Nat, m~Nat
    n
