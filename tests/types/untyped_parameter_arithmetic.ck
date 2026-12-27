module untyped_parameter_arithmetic

# What arithmetic on a name whose type isn't written is used as is asked of
# the result, not of the name, whichever use comes first.
record Tag n : n~Int
    x~Int

record V n : n~Nat
    x~Int

fn sum_first vs t -> r : vs~List (V (n + 1)), t~Tag n, r~Int
    t.x

fn sum_last t vs -> r : vs~List (V (n + 1)), t~Tag n, r~Int
    t.x

fn fine t -> r : t~Tag (-1), r~Int
    sum_first [] t + sum_last t []

fn refused_first t -> r : t~Tag (-2), r~Int
    sum_first [] t

fn refused_last t -> r : t~Tag (-2), r~Int
    sum_last t []

fn relied_on n vs -> r : vs~List (V (n + 1)), r~Nat
    n + 1

fn not_a_nat n vs -> r : vs~List (V (n + 1)), r~Nat
    n

fn name_last vs us t -> r : vs~List (V (n + 1)), us~List (V n), t~Tag n, r~Int
    t.x

fn name_first t us vs -> r : vs~List (V (n + 1)), us~List (V n), t~Tag n, r~Int
    t.x

fn refused_name t -> r : t~Tag (-1), r~Int
    name_last [] [] t + name_first t [] []

fn in_condition n -> r : natural (2 * n - 3) >= 0, r~Int
    n

fn natural n -> r : n~Nat, r~Nat
    n

fn use_condition u -> r : u~Unit, r~Int
    in_condition 2 + in_condition 1

enum Holds
    Held vs t : vs~List (V (n + 1)), t~Tag n

fn use_constructor t -> r : t~Tag (-2), r~Holds
    Held [] t
