module equal_long

# `==` takes stack independent of the values' size, as building them does:
# along a list (the last field) and along a chain nested in the first field.

enum Snoc
    Lin
    Snoc s n : s~Snoc, n~Nat

fn long n -> r : n~Nat, r~List Nat
    if n == 0 then [] else 1 :: long (n - 1)

fn snoc_onto s n -> r : s~Snoc, n~Nat, r~Snoc
    decreasing n
    if n == 0 then s else snoc_onto (Snoc s 1) (n - 1)

lemma long_lists_equal
    ensures long 4000000 == long 4000000
lemma long_snocs_equal
    ensures snoc_onto Lin 4000000 == snoc_onto Lin 4000000
lemma long_ones
    ensures long 3 == [1, 1, 1]
