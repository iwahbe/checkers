module kind_marks_class_types

# What an instance gives for a class's type counts where a kind has marks, by
# the class's type's name and in a type that holds it.

export class Carrier t
    type C

export record W t : Carrier t
    c~Carrier.C t

export record Pos f : f~(+Type -> Type)
    n~Nat

export record Neg f : f~(-Type -> Type)
    n~Nat

instance Carrier (List a)
    type C = a

instance Carrier (Option a)
    type C = a -> Int

export fn held p q -> n : p~Pos (\a -> Carrier.C (List a)), q~Pos (\a -> W (List a)), n~Nat
    p.n + q.n

export fn taken p q -> n : p~Neg (\a -> Carrier.C (Option a)), q~Neg (\a -> W (Option a)), n~Nat
    p.n + q.n

export fn not_held p -> n : p~Pos (\a -> Carrier.C (Option a)), n~Nat
    p.n

export fn not_held_by_w p -> n : p~Pos (\a -> W (Option a)), n~Nat
    p.n

export fn not_taken p -> n : p~Neg (\a -> Carrier.C (List a)), n~Nat
    p.n

export fn not_taken_by_w p -> n : p~Neg (\a -> W (List a)), n~Nat
    p.n

# No value of it holds its argument, so either mark is kept.
export record Tag a
    n~Nat

export fn neither p q -> n : p~Pos Tag, q~Neg Tag, n~Nat
    p.n + q.n

# In what an instance gives, a type constructor's kind says how it holds its
# argument.
export record At f : f~(+Type -> Type)
    n~Nat

export enum Good f : f~(+Type -> Type)
    Leaf
    Node w : w~W (At f)

instance Carrier (At f)
    type C = f (Good f)

export record Of f : f~(-Type -> Type)
    n~Nat

export enum Bad f : f~(-Type -> Type)
    End
    More w : w~W (Of f)

instance Carrier (Of f)
    type C = f (Bad f)
