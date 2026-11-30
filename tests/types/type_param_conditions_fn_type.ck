module type_param_conditions_fn_type

# A type's conditions on its parameters, where it is written in a function
# type's result: they must hold for every value of the function type's
# parameters, with what their types and the signature's preconditions say.

record Box size : size~Int, size > 0
    tag~Int

fn by_type g -> r : g~(n~Nat -> Box (n + 1)), r~Int
    0

fn by_precondition k g -> r : k~Int, g~(n~Nat -> Box (n + k)), k > 0, r~Int
    0

fn by_own_precondition g -> r : g~(n~Int -> Box n, n > 0), r~Int
    0

fn nested g -> r : g~(n~Nat -> (m~Nat -> Box (n + m + 1))), r~Int
    0

record Holder
    f~(n~Nat -> Box (n + 1))
    g~(n~Int -> Box n, n > 0)

fn unknown g -> r : g~(n~Int -> Box (n + 1)), r~Int
    0
