module axiom_computed_field

# What a call promises of a `Box True`, whose number is positive, isn't known
# of any other box.
type Pos = n~Int, n > 0

enum Box b : b~Bool
    Full x : x~(if b then Pos else Int)
    Empty

fn read t -> r : t~Box True, r~Int, r > 0
    match t
        Full x -> x
        Empty  -> 1

fn pass t -> r : t~Box True, r~Int
    read t

# Not at `n = 0`.
lemma known n : n~Int
    ensures (if n > 0 then pass (Full n) else n) == n and n > 0

fn keep b t -> r : b~Bool, t~Box b, r~Box b
    t

fn number b t -> r : b~Bool, t~Box b, r~Int, b implies r > 0
    match b
        True  -> read t
        False -> 0

fn call b t -> r : b~Bool, t~Box b, r~Int
    number b t

# Not where `b` is `False`.
lemma unknown b t : b~Bool, t~Box b
    ensures call b t > 0

# Not where `b` is `False`.
lemma quantified b : b~Bool
    ensures forall t : t~Box b, call b t > 0

# True: `read` promises it.
lemma right t : t~Box True
    ensures pass (keep True t) > 0
