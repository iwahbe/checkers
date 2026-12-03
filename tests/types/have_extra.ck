module have_extra

lemma plain y : y~Nat
    ensures y + 1 > y

lemma one_var y : y~Nat
    ensures forall x : x~Nat, x + y >= y

fn bare x -> r : x~Int, h: x == x, r~Bool, r
    have h x
    True

lemma use y : y~Nat
    ensures y + 1 > y
    proof
        have plain y 3
        have plain y 3 4
        have one_var y 1 2
