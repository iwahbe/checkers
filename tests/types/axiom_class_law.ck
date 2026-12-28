module axiom_class_law

# What a class's lemma says is known only of the type's values: a `Tag`'s
# field is positive.
class Low a
    fn val x -> r : x~a, r~Int
    lemma positive x : x~a
        ensures val x > 0

record Tag
    tag~Int, tag > 0

instance Low Tag
    fn val x
        x.tag
    lemma positive x
        proof
            auto

fn read x -> r : Low a, x~a, r~Int, r > 0
    have Low.positive x
    Low.val x

# Not at `n = 0`.
lemma wrong n : n~Int
    ensures (if n > 0 then read (Tag n) else n) == n and n > 0
