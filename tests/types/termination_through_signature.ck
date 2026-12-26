# A function's signature uses what it names: its conditions are facts where
# it is called, and in its own proof. So a function whose body calls one
# whose signature names it back recurses, and must terminate like any
# recursion: otherwise its postcondition would be a fact in its own proof.
module termination_through_signature

enum Tree
    Leaf
    Node kids : kids~List Tree

# `by_post` returns `x` and promises more; `names_it`'s postcondition names
# `by_post x` back, on the same `x`.
fn by_post x -> r : x~Nat, r~Nat, r > x
    names_it x

fn names_it x -> r : x~Nat, r~Nat, r == by_post x
    x

# The same with only a size to guess: structural recursion, not smaller.
fn walk t -> r : t~Tree, r~Nat, r > 0
    named t

fn named t -> r : t~Tree, r~Nat, r == walk t
    0

# With measures, the signature's use must make the measure smaller too.
fn down x -> r : x~Nat, r~Nat, r > x + 5
    decreasing x
    if x == 0 then 6 else up (x - 1)

fn up x -> r : x~Nat, r~Nat, r == down (x + 1)
    decreasing x
    x

# Smaller at every use, in the body and in the signature: an induction.
fn outer x -> r : x~Nat, r~Nat, r >= x
    decreasing 2 * x + 1
    if x == 0 then 0 else inner x

fn inner x -> r : x~Nat, x >= 1, r~Nat, r == outer (x - 1) + 1
    decreasing 2 * x
    outer (x - 1) + 1
