module class_type_positivity_stuck

class Carrier t
    type C

# A recursive function isn't followed to its end, so a type it reaches may be
# anywhere in what it gives.
enum Direct
    MkDirect c : c~Carrier.C Direct
    EndDirect

instance Carrier Direct
    type C = nest 1

fn nest n -> t : n~Nat, t~Type
    if n == 0 then Direct -> Int else List (nest (n - 1))

# Said by an equation of a type the function gives.
enum Unit1
    Unit1

enum Rep t : t~Type
    Is : t == Carrier.C Unit1

fn reps n t -> r : n~Nat, t~Type, r~Type
    if n == 0 then Rep t else List (reps (n - 1) t)

enum Said
    MkSaid w x : w~reps 1 t, x~t

instance Carrier Unit1
    type C = Said -> Int

# Accepted: a number computed from the type's values holds none of them.
record Sized n : n~Nat
    x~Int

enum Counted
    MkCounted c : c~Carrier.C Counted
    EndCounted

instance Carrier Counted
    type C = Sized (count EndCounted)

fn count x -> n : x~Counted, n~Nat
    match x
        EndCounted  -> 0
        MkCounted _ -> 1

# Accepted: the function puts its argument where it is positive.
enum Given
    MkGiven c : c~Carrier.C Given
    EndGiven

instance Carrier Given
    type C = list 1 Given

fn list n a -> t : n~Nat, a~Type, t~Type
    if n == 0 then a else List (list (n - 1) a)
