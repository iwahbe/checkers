module kind_marks_conditions

# A condition is asked through a type constructor whose kind has a mark, and
# through a type that only takes its parameter.

record Holds n a : n~Nat, a~Type
    x~a

record Takes n a : n~Nat, a~Type
    run~(a -> Int)

record Pos f : f~(+Type -> Type)
    x~f Int

record Neg f : f~(-Type -> Type)
    x~f Int

fn pos_given x -> r : x~Pos (Holds (-1)), r~Int
    0

fn neg_given x -> r : x~Neg (Takes (-1)), r~Int
    0

record Rest f : f~(+Type -> Int -> Type)
    x~f Int 0

record Last a n : a~Type, n~Nat
    x~a

fn rest x -> r : x~Rest Last, r~Int
    0

record Tag n : n~Int
    t~Int

lemma pos_implicit f x t : f~ghost (+Type -> Type), x~f (Holds n Int), t~Tag n
    ensures n >= 0

lemma neg_implicit f x t : f~ghost (-Type -> Type), x~f (Holds n Int), t~Tag n
    ensures n >= 0

record Sink a : a~Type
    run~(a -> Int)

lemma pos_false u : u~Unit
    ensures False
    proof
        have pos_implicit List [] (the (Tag (-1)) (Tag 3))
        auto

lemma neg_false u : u~Unit
    ensures False
    proof
        have neg_implicit Sink (Sink (\_ -> 0)) (the (Tag (-1)) (Tag 3))
        auto

fn pos_narrow f x -> r : f~ghost (+Type -> Type), x~f Int, r~f Nat
    x

fn neg_widen f x -> r : f~ghost (-Type -> Type), x~f Nat, r~f Int
    x
