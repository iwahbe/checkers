module reexport_errors.a

export fn same -> n : n~Nat
    1

fn hidden -> n : n~Nat
    1

internal record Radius
    r~Nat

internal fn radius n -> r : n~Nat, r~Radius
    Radius n

internal fn grow r -> s : r~Radius, s~Radius, s.r > r.r
    Radius (r.r + 1)
