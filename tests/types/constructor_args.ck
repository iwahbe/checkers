module constructor_args

# A type constructor given as an argument is compared as what it gives.
record Holds f : f~(Type -> Type)
    of~f Bool

fn partly x -> r : x~Holds (Pair Int), r~Holds (Pair Nat)
    x

fn lambda x -> r : x~Holds (\y -> List (Int, y)), r~Holds (\y -> List (Nat, y))
    x

fn dropped x -> r : x~Holds (Pair Nat), r~Holds (Pair Int)
    x

# One a record holds, applied: nothing says how it uses its argument.
record Box
    f~(Type -> Type)

fn field b x -> r : b~ghost Box, x~b.f Int, r~b.f Nat
    x
