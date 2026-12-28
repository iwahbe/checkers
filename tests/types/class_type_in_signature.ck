module class_type_in_signature

import std.seq (Seq)

# In a lemma's statement and a function's signature too, a class's type at
# an instance of the same module is the type the instance gives, wherever
# the instance is declared.

record Bits
    n~Nat

lemma stated xs y : xs~Bits, y~Int, y == 1
    ensures match xs
        []     -> True
        x :: _ -> x == y

fn given xs y -> r : xs~Bits, y~Int, r~Int,
                     match xs
                         []     -> True
                         x :: _ -> x == y
    y

instance Seq Bits
    type Elem = Int
    fn uncons b
        if b.n == 0 then None else Some (1, Bits (b.n - 1))
