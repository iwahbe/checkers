module call_in_alias_base

# A call in the conditions of the alias an alias refines is a call of every
# use of it: a recursive one is checked for termination.

type Same n = k~Nat, k == walk n

type Wider n = k~Same n, k >= 0

fn walk n -> r : n~Nat, r~Nat, r > n
    have n~Wider n
    n
