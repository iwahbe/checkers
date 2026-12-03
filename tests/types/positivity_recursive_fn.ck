module positivity_recursive_fn

# A recursive function that gives a type, stuck on a variable, holds its
# arguments where its parameters put them: their polarity is worked out
# from its body, as a type's parameters are from its constructors.

enum Peano
    Zero
    Succ p : p~Peano

# Holds `a` only positively, through itself.
fn nest n a -> t : n~Peano, a~Type, t~Type
    match n
        Zero   -> a
        Succ k -> List (nest k a)

enum Deep
    Leaf
    Node n kids : n~Peano, kids~nest n Deep

# Passes `a -> Nat` to itself.
fn flip n a -> t : n~Peano, a~Type, t~Type
    match n
        Zero   -> List a
        Succ k -> flip k (a -> Nat)

enum Flipped
    LeafFlipped
    NodeFlipped n kids : n~Peano, kids~flip n Flipped       # error E0354

# Two functions that call each other.
fn evens n a -> t : n~Peano, a~Type, t~Type
    match n
        Zero   -> a
        Succ k -> List (odds k a)

fn odds n a -> t : n~Peano, a~Type, t~Type
    match n
        Zero   -> Option a
        Succ k -> evens k (a, a)

enum Mutual
    LeafMutual
    NodeMutual n kids : n~Peano, kids~evens n Mutual

# A type's parameter's polarity is worked out through such a function.
record Nested v
    n~Peano
    f~nest n v

enum ThroughNest
    LeafNest
    NodeNest x : x~Nested ThroughNest

record Flips v
    n~Peano
    f~flip n v

enum ThroughFlip
    LeafFlip
    NodeFlip x : x~Flips ThroughFlip                        # error E0354

# Marks are checked the same way.
export abstract record PlusNest +v : v~Type
    n~Peano
    f~nest n v

export abstract record PlusFlip +v : v~Type
    n~Peano
    f~flip n v                                              # error E0359

export abstract record MinusNest -v : v~Type
    n~Peano
    f~(nest n v -> Nat)
