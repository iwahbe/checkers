module join_invariant

# A value holding a type parameter in an invariant position decides it
# exactly: the other values are checked against it, not joined with it.

export abstract record Cell v : v~Type
    item~v

export fn cell_nat -> c : c~Cell Nat
    Cell 0

export fn take c x -> r : c~Cell a, x~a, r~Int
    0

export fn take_late x c -> r : x~a, c~Cell a, r~Int
    0

export fn by_first -> r : r~Int
    take cell_nat (-5)                          # error E0450

export fn by_second -> r : r~Int
    take_late (-5) cell_nat                     # error E0450

export fn fits -> r : r~Int
    take cell_nat 5

# Inside a covariant one: a `List (Cell Nat)` still says `a` is `Nat`.
export fn take_all cs x -> r : cs~List (Cell a), x~a, r~Int
    0

export fn in_list -> r : r~Int
    take_all [cell_nat] (-5)                    # error E0450

# Covariant positions still join.
export fn pick x y -> r : x~a, y~a, r~a
    x

export fn joined n -> r : n~Nat, r~Int
    pick n (-5)
