module type_clause_instance_later_param

# An instance whose head mentions a type with class clauses in its header
# has them in its context, so each of its functions takes them from there,
# whichever parameter has the instance's type: a default it takes, and a
# function it writes.

record Box s : Ord s
    items~List s

class Count s
    fn count x -> n : x~s, n~Nat
    fn twice k x -> n : k~Nat, x~s, n~Nat
        k * count x

instance Count (Box s)
    fn count b
        Seq.len b.items

# `Seq`'s defaults `at_least n xs` and `split_at n xs`.
instance Seq (Box s)
    type Elem = s
    fn uncons b
        None

# Two clauses, and the instance's type the third parameter.
record Pair a b : Ord a, Add b
    key~a
    weight~b

class Weigh t
    fn weigh x -> n : x~t, n~Nat
    fn scaled k m x -> n : k~Nat, m~Nat, x~t, n~Nat
        k * m * weigh x
    fn written k m x -> n : k~Nat, m~Nat, x~t, n~Nat

instance Weigh (Pair a b)
    fn weigh p
        1
    fn written k m p
        k + m

# A type in the class's signature at a type variable of the function's own:
# its clause is an implicit parameter of the dictionary's field, and of the
# instance's function, whichever parameter has the type.
class Measure t
    fn measure k x b -> n : k~Nat, x~t, b~Box u, n~Nat
        k

instance Measure Bool
    fn measure k x b
        if x then k + 1 else k

lemma count_default_twice
    ensures Count.twice 2 (Box [1, 2, 3]) == 6
lemma seq_default_at_least
    ensures Seq.at_least 0 (Box [1])
lemma weigh_default_scaled
    ensures Weigh.scaled 2 3 (Pair 1 2) == 6
lemma weigh_written_override
    ensures Weigh.written 2 3 (Pair 1 2) == 5
lemma measure_own_type_var
    ensures Measure.measure 1 True (Box [True]) == 2
