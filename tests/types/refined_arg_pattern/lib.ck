module refined_arg_pattern.lib

export record Box
    get~(Int -> Nat)

export fn wrap f -> b : f~(Nat -> Nat), b~Box
    Box (\n -> f 0)
