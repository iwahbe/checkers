module axiom_given_functor

# As `axiom_given_function`, with the function given to a class's function.
type Pos = n~Int, n > 0

fn same x -> r : x~Pos, r~Pos
    x

class Cup f
    fn over g x -> y : g~(a -> b), x~f a, y~f b

record One a
    one~a

instance Cup One
    fn over g x
        One (g x.one)

fn bring x -> y : Cup f, x~f Pos, y~f Pos
    Cup.over same x

fn inner x -> y : x~One Pos, y~One Pos
    bring x

# Not at `n = 0`.
lemma wrong n : n~Int
    ensures (if n > 0 then (inner (One n)).one else n) == n and n > 0
