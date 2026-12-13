module reexport.square

export enum Square
    Unit
    Side n : n~Nat

export transparent fn side s -> n : s~Square, n~Nat
    match s
        Unit   -> 1
        Side n -> n

export record Corner
    at~Nat
