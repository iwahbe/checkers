module reexported.circle

export fn area r -> a : r~Nat, a~Nat
    3 * r * r

internal fn twice x -> y : x~Nat, y~Nat
    x + x

export fn unlisted -> n : n~Nat
    0
