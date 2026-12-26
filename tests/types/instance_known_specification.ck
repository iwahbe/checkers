module instance_known_specification

# In a specification, as in a body, a call at a known instance whose function
# requires less than its class's has the instance's result type: else `wrong`
# and `use_wrong` would prove `False`.

class Pos a
    fn pos w x -> r : w~a, x~Int, x > 0, r~Option Nat

record Box
    v~Int

instance Pos Box
    fn pos w x -> r : w~Box, x~Int, r~Option (n~Int, n == x)
        Some x

fn natural x -> r : x~Nat, r~Bool, r
    x >= 0

lemma wrong n : n~Int
    ensures match pos (Box 0) n
        Some v -> natural v
        None   -> True

lemma use_wrong x : x~Int
    ensures False
    proof
        have wrong (-1)

lemma right n : n~Int, n >= 0
    ensures match pos (Box 0) n
        Some v -> natural v
        None   -> True
