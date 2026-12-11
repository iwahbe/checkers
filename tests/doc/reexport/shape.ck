# Shapes, and how to measure them.
module shape

# Twice `n`; [half] undoes it. A link in a declaration's description
# resolves in its own module, wherever it is documented.
internal fn twice n -> m : n~Nat, m~Nat,
                           m == n + n
    n + n

# A circle's radius.
export record Radius
    # Its length.
    r~Nat

internal fn hidden n -> m : n~Nat, m~Nat
    n

# Half of `n`, rounded down.
export fn half n -> m : n~Nat, m~Nat
    n / 2

# What has a size.
export class Sized a
    # The size of `x`.
    fn size_of x -> n : x~a, n~Nat
