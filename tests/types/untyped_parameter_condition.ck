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

fn sum_first n vs t -> r : vs~List (V (n + 1)), t~Tag n, r~Nat
    n

fn sum_last n t vs -> r : vs~List (V (n + 1)), t~Tag n, r~Nat
    n

fn use_sums t -> r : t~Tag (-1), r~Nat
    sum_first (-1) [] t + sum_last (-1) t []

fn compared n t small -> r : t~Tag n, small~U8, n < small, r~Int
    n

fn fine t -> r : t~Tag (-1), r~Int
    compared (-1) t 3
