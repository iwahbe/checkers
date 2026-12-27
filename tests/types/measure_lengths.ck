# Functions that call each other share one measure, whose parts are compared
# in order. Where a measure has fewer parts than another, the missing last
# ones are less than any part.
module measure_lengths

enum Tree
    Leaf
    Node l r : l~Tree, r~Tree

fn more n -> r : n~Nat, r~Nat
    decreasing (n, 1)
    fewer n

fn fewer n -> r : n~Nat, r~Nat
    decreasing n
    if n == 0 then 0 else more (n - 1)

# Less than a last part of `0`, too.
fn zero n k -> r : n~Nat, k~Nat, r~Nat
    decreasing (n, k)
    if k == 0 then none n else zero n (k - 1)

fn none n -> r : n~Nat, r~Nat
    decreasing n
    if n == 0 then 0 else zero (n - 1) 5

# Three lengths.
fn three n m k -> r : n~Nat, m~Nat, k~Nat, r~Nat
    decreasing (n, m, k)
    if k > 0 then three n m (k - 1) else two n m

fn two n m -> r : n~Nat, m~Nat, r~Nat
    decreasing (n, m)
    if m > 0 then three n (m - 1) 7 else one n

fn one n -> r : n~Nat, r~Nat
    decreasing n
    if n > 0 then three (n - 1) 7 7 else 0

# The missing part is a size in the other, whatever tree it is of.
fn tree n t -> r : n~Nat, t~Tree, r~Nat
    decreasing (n, size t)
    match t
        Leaf     -> count n
        Node l r -> tree n l + tree n r

fn count n -> r : n~Nat, r~Nat
    decreasing n
    if n == 0 then 0 else tree (n - 1) (Node Leaf Leaf)

# Lemmas that use each other the same way.
lemma up n : n~Nat
    ensures n + 0 == n
    proof
        decreasing (n, 1)
        if n == 0 then auto else have down (n - 1)

lemma down n : n~Nat
    ensures n + 0 == n
    proof
        decreasing n
        if n == 0 then auto else have up (n - 1)
