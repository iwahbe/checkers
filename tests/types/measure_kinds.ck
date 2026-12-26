# A size only compares with a size, so the measures of functions that call
# each other are sizes in all of them, or numbers in all.
module measure_kinds

enum Tree
    Leaf
    Node l r : l~Tree, r~Tree

fn by_size n t -> r : n~Nat, t~Tree, r~Nat
    decreasing size t
    match t
        Leaf     -> 0
        Node l _ -> by_number 3 l

fn by_number n t -> r : n~Nat, t~Tree, r~Nat
    decreasing n    # error E0304
    if n == 0 then 0 else by_size n t

# Sizes of different types compare.
fn tree t -> n : t~Tree, n~Nat
    decreasing (size t, 1)
    trees [t]

fn trees ts -> n : ts~List Tree, n~Nat
    decreasing size ts
    match ts
        []        -> 0
        t :: rest -> 1 + trees rest

# Two that differ only in a part the first one lacks.
fn first n t -> r : n~Nat, t~Tree, r~Nat
    decreasing n
    if n == 0 then 0 else second (n - 1) t

fn second n t -> r : n~Nat, t~Tree, r~Nat
    decreasing (n, size t)
    third n 3 t

fn third n m t -> r : n~Nat, m~Nat, t~Tree, r~Nat
    decreasing (n, m)    # error E0304
    first n t
