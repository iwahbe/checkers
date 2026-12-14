# A condition at a use speaks of the use's arguments. An argument taken
# apart from a call's result by a `let` pattern is that local, not the
# call again: the call is checked where the `let` makes it.
module termination_let_parts

enum Tree
    Leaf
    Node kids : kids~List Tree

record Acc
    count~Nat

# `walk_all`'s postcondition names its parameter `a`, given `a1`, a part
# of `walk a t`'s result.
fn walk a t -> r : a~Acc, t~Tree, r~(Acc, Nat)
    match t
        Leaf      -> (a, 0)
        Node kids -> walk_all a kids

fn walk_all a ts -> r : a~Acc, ts~List Tree, r~(Acc, Nat), a.count >= 0
    match ts
        []        -> (a, 0)
        t :: rest ->
            let (a1, _) = walk a t
            walk_all a1 rest

# The same through a function outside the cycle, whose postcondition
# names its parameter.
fn bump a -> r : a~Acc, r~Acc, r.count == a.count + 1
    Acc (a.count + 1)

fn walk2 a t -> r : a~Acc, t~Tree, r~(Acc, Nat)
    match t
        Leaf      -> (a, 0)
        Node kids ->
            let (a1, n) = walk_all2 a kids
            (bump a1, n)

fn walk_all2 a ts -> r : a~Acc, ts~List Tree, r~(Acc, Nat)
    match ts
        []        -> (a, 0)
        t :: rest ->
            let (a1, _) = walk2 a t
            walk_all2 a1 rest
