# A typing's name that isn't in the header is no declaration of its name.
module named_not_parameter

fn x -> r : r~Int
    0

fn f y -> r : y~Int, x~Int, r~Int
    y

lemma l y : y~Int, x~Int
    ensures y == y

enum E a : x~Type
    K : x~Int

lemma every
    ensures forall y : y~Int, x~Int.y == y
