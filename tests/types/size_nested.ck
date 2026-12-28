# Sizes of a type that holds itself at a larger argument.
module size_nested

enum Nest a
    Flat x : x~a
    Deep n : n~Nest (List a)

fn by_size n -> r : n~Nest a, r~Nat
    decreasing size n
    match n
        Flat _ -> 0
        Deep m -> 1 + by_size m

lemma flat x y : x~List Int, y~List Int, size x < size y
    ensures size (Flat x) < size (Flat y)

lemma deep x y : x~Nest (List Int), y~Nest (List Int), size x < size y
    ensures size (Deep x) < size (Deep y)

# Nothing gets smaller, nor does a size, of a type without end.
fn spin n k -> r : n~Nest Int, k~Nat, r~Nat
    spin n (k + 1)    # error E0301

lemma same x y : x~Nest Int, y~Nest Int
    ensures size x == size y    # error E0450
