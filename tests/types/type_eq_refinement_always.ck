module type_eq_refinement_always

# A type without a refinement has every value of its type, so it is one with
# a refinement that always holds, and with no other.

type Any = n~Int, n >= 0 or n < 0

type Digit = n~Nat, n < 10

enum Is a b : a~Type, b~Type
    Refl : a == b

record Cell a : a~Type
    set~(a -> a)

fn equation -> r : r~Is Int Any
    Refl

fn equation_inside -> r : r~Is (List Any -> Option Int) (List Int -> Option Any)
    Refl

fn cell c -> r : c~Cell Int, r~Cell Any
    c

fn cell_back c -> r : c~Cell Any, r~Cell Int
    c

fn param c -> r : c~f Int, r~f Any
    c

fn known n c -> r : n~Int, n > 0, c~Cell Int, r~Cell (m~Int, m > 0 or n > 0)
    c

fn equation_narrower -> r : r~Is Int Nat
    Refl                                        # error E0450

fn equation_defined_over -> r : r~Is Digit Nat
    Refl                                        # error E0450

fn cell_narrower c -> r : c~Cell Int, r~Cell Nat
    c                                           # error E0450

fn cell_defined_over c -> r : c~Cell Digit, r~Cell Nat
    c                                           # error E0450
