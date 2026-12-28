module axiom_tree_size

# What a function recursing by `size` promises is known only of the trees a
# program has.
type Pos = n~Int, n > 0

enum Tree
    Leaf
    Node n kids : n~Pos, kids~List Tree

fn weight t -> r : t~Tree, r~Int, r >= size_like t
    decreasing size t
    match t
        Leaf        -> 0
        Node n kids -> n + weights kids

fn size_like t -> r : t~Tree, r~Int
    match t
        Leaf        -> 0
        Node _ kids -> 1

fn weights ts -> r : ts~List Tree, r~Int, r >= 0
    decreasing size ts
    match ts
        []        -> 0
        t :: rest -> 0

# Not at `n = 0`.
lemma wrong n : n~Int
    ensures (if n > 0 then weight (Node n []) else 1) >= 1 and n > 0
