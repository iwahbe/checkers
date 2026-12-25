module axiom_type_parameter

# What a generic function gives is known at a refined type only of its values,
# whether it recurses on the list, by `size`, or compares with `==`.
type Pos = n~Int, n > 0

fn last d xs -> y : d~a, xs~List a, y~a
    match xs
        []        -> d
        x :: rest -> last x rest

fn last_positive d xs -> y : d~Pos, xs~List Pos, y~Pos
    last d xs

# Not at `n = 0`.
lemma by_list n : n~Int
    ensures (if n > 0 then last_positive 1 [n] else n) == n and n > 0

enum Tree a
    Leaf
    Node it kids : it~a, kids~List (Tree a)

fn deep d t -> y : d~a, t~Tree a, y~a
    decreasing size t
    match t
        Leaf            -> d
        Node x []       -> x
        Node _ (k :: _) -> deep d k

fn deep_positive t -> y : t~Tree Pos, y~Pos
    deep 1 t

# Not at `n = 0`.
lemma by_size n : n~Int
    ensures (if n > 0 then deep_positive (Node n []) else n) == n and n > 0

fn either x y -> r : Eq a, x~a, y~a, r~a, r == x or r == y
    if x == y then x else y

fn either_positive x y -> r : x~Pos, y~Pos, r~Pos
    either x y

# Not at `n = 0`.
lemma by_equality n : n~Int
    ensures (if n > 0 then either_positive n n else n) == n and n > 0
