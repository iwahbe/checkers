module spec_div_index

# Division and indexing in a lemma's statement owe what they owe in a body.
lemma div_by n d : n~Nat, d~Nat
    ensures n / d * 0 == 0

lemma rem_by n d : n~Nat, d~Nat
    ensures n % d * 0 == 0

lemma at xs i : xs~Array Int, i~Nat
    ensures xs[i] * 0 == 0

# Each is proved where a precondition before it says so.
lemma div_guarded n d : n~Nat, d~Nat, d > 0
    ensures n / d * d <= n

lemma at_guarded xs i : xs~Array Int, i~Nat, i < len xs
    ensures xs[i] * 0 == 0
