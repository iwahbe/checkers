module nested_class

class Grow s
    type Next

enum Chain s : Grow s
    End
    More head next : head~s, next~Grow.Next s

instance Grow (List a)
    type Next = Chain (List (List a))

instance Grow Int
    type Next = Chain Int

# Larger at each level.
fn grows c -> r : c~Chain (List Nat), r~(Pair Int (Option (Chain (List (List Nat))))), r.first >= 0
    match c
        More (Cons x _) next -> (x, Some next)
        More Nil next        -> (0, Some next)
        End                  -> (0, None)

fn grows_twice c -> r : c~Chain (List Nat), r~(Pair Int (Option (Chain (List (List (List Nat)))))), r.first >= 0
    match c
        More _ (More (Cons (Cons x _) _) next) -> (x, Some next)
        More _ (More _ next)                   -> (0, Some next)
        More _ End                             -> (0, None)
        End                                    -> (0, None)

fn grows_bad c -> r : c~Chain (List Nat), r~(Pair Int (Option (Chain (List (List Nat))))), r.first >= 1
    match c
        More (Cons x _) next -> (x, Some next)
        More Nil next        -> (1, Some next)
        End                  -> (1, None)

# The same at each level.
lemma same c : c~Chain Int
    ensures match c
        More x (More y (More z _)) -> x + y + z == z + y + x
        _                          -> True

lemma built c : c~Chain Int
    ensures More 1 (More 2 c) != More 1 (More 3 c)

lemma same_bad c : c~Chain Int
    ensures match c
        More x (More y _) -> x == y
        _                 -> True
