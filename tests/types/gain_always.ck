module gain_always

# A refinement inside a type is gained where every value of the type has it.

export abstract record Sink -t : t~Type
    take~(t -> Bool)

export fn element xs -> r : xs~List Int, r~List (n~Int, n >= 0 or n < 0)
    xs

export fn nested xs -> r : xs~List (Option (Int, Bool)), r~List (Option ((n~Int, n >= 0 or n < 0), Bool))
    xs

export fn result f -> r : f~(Int -> Int), r~(Int -> (n~Int, n >= 0 or n < 0))
    f

export fn parameter f -> r : f~((n~Int, n >= 0 or n < 0) -> Int), r~(Int -> Int)
    f

export fn functions fs -> r : fs~List ((n~Int, n >= 0 or n < 0) -> Int), r~List (Int -> Int)
    fs

export fn taken s -> r : s~Sink (n~Int, n >= 0 or n < 0), r~Sink Int
    s

# By a fact in scope.
export fn by_fact k xs -> r : k~Int, k > 0, xs~List Int, r~List (n~Int, n > 0 or k > 0)
    xs

# Where nothing runs.
export fn unreachable k xs -> r : k~Int, xs~List Int, r~List Nat
    if k > 0 and k < 0 then xs else []
