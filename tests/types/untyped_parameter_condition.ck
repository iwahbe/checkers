module untyped_parameter_condition

# A parameter with no typing has those its uses in the signature give it.
record Tag n : n~Int
    x~Int

record V n : n~Nat
    x~Int

fn used n vs -> r : vs~List (V n), r~Nat
    n

fn use u -> r : u~Unit, r~Nat
    used (-1) []

fn compared n t small -> r : t~Tag n, small~U8, n < small, r~Int
    n

fn fine t -> r : t~Tag (-1), r~Int
    compared (-1) t 3
