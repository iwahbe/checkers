module reexported.shapes

export import reexported.circle (area)
internal import reexported.circle (twice)

export fn perimeter r -> p : r~Nat, p~Nat
    6 * r
