module spec_obligations_types

# In a refinement inside a type, an alias and a type's conditions on its
# parameters, `Nat` subtraction owes what it owes in a body.
fn in_result n -> r : n~Nat, r~(m~Nat, m - 1 + 1 == m)
    n

type Gap = n~Nat, n - 1 + 1 == n

fn in_function f -> r : f~(n~Nat -> Nat, n - 1 + 1 == n), r~Nat
    0

record Below lo hi : lo~Nat, hi~Nat, hi - lo >= 0
    gap~Nat

# Each predicate may rely on those written before it.
fn in_result_after n -> r : n~Nat, r~(m~Nat, m >= 1, m - 1 + 1 == m)
    n + 1

type GapAfter = n~Nat, n >= 1, n - 1 + 1 == n

fn in_function_after f -> r : f~(n~Nat -> Nat, n >= 1, n - 1 + 1 == n), r~Nat
    f 1

record Ordered lo hi : lo~Nat, hi~Nat, lo <= hi, hi - lo >= 0
    gap~Nat
