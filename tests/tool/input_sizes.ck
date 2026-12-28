# Inputs of types that hold themselves through lists and other types: a
# value's size bounds how many parts it has, so 100 cases are made at once.
module input_sizes

import std.string (String)

enum Rose
    Leaf
    Branch xs : xs~List Rose

# Every constructor holds the type.
record Tree
    value~Int
    kids~List Tree

# Each `Option` could hold another.
record Three
    a~Option Three
    b~Option Three
    c~Option Three

enum Stmt
    Skip
    Block body : body~List Stmt
    Eval e     : e~Expr

enum Expr
    Lit n     : n~Int
    Do s next : s~Stmt, next~Expr

# The fields after a list keep what they need.
record Kept
    xs~List (List Int)
    a~(Int, Int)
    b~(Int, (Int, Int))

fn leaves t -> n : t~Rose, n~Nat
    match t
        Leaf      -> 1
        Branch xs -> all_leaves xs

fn all_leaves ts -> n : ts~List Rose, n~Nat
    match ts
        []        -> 0
        t :: rest -> leaves t + all_leaves rest

fn depth t -> n : t~Rose, n~Nat
    match t
        Leaf      -> 0
        Branch xs -> 1 + deepest xs

fn deepest ts -> n : ts~List Rose, n~Nat
    match ts
        []        -> 0
        t :: rest ->
            let (a, b) = (depth t, deepest rest)
            if a < b then b else a

fn total xss -> n : xss~List (List Int), n~Nat
    match xss
        []         -> 0
        xs :: rest -> 1 + len xs + total rest

fn tuples xss -> n : xss~List (List (Int, Int)), n~Nat
    match xss
        []         -> 0
        xs :: rest -> 1 + 2 * len xs + tuples rest

test bounded t -> ok : t~Rose, ok~Bool, ok
    leaves t <= 100

test lists_bounded xss -> ok : xss~List (List Int), ok~Bool, ok
    total xss <= 100

# A tuple is a part, as an element is.
test tuples_bounded xss -> ok : xss~List (List (Int, Int)), ok~Bool, ok
    tuples xss < 100

# The smallest `Kept` has four parts.
test kept k -> ok : k~Kept, ok~Bool, ok
    4 + total k.xs < 100

test trees t -> ok : t~Tree, ok~Bool, ok
    t == t

test options t -> ok : t~Three, ok~Bool, ok
    t == t

test mutual s -> ok : s~Stmt, ok~Bool, ok
    s == s

test strings s -> ok : s~(List String, Array (List String)), ok~Bool, ok
    s == s

# Some inputs are wide, some deep: these fail, and are shrunk.
test wide t -> ok : t~Rose, ok~Bool, ok
    match t
        Leaf      -> True
        Branch xs -> len xs < 12

test deep t -> ok : t~Rose, ok~Bool, ok
    depth t < 5
