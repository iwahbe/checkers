module type_eq_refinement_spec

# In a specification too, a case its type equations rule out needn't be
# covered, by their refinements as by their shapes; any other must be.

enum E t : t~Type
    IsNat  : t == Nat
    IsInt  : t == Int
    IsBool : t == Bool
    IsPos  : t == (n~Int, n > 0)
    Other

lemma ruled_out e x : e~E Nat, x~Int, x == 1
    ensures match e
        IsNat -> x > 0
        Other -> x == 1

lemma same_values e x : e~E (n~Int, n >= 1), x~Int, x == 1
    ensures match e                             # error E0240: `IsPos`
        Other -> x > 0

lemma nested e x : e~Option (E Nat), x~Int, x == 1
    ensures match e                             # error E0240: `Some IsNat`
        None       -> x > 0
        Some Other -> x > 0

lemma another_case e x : e~E Nat, x~Option Int, x == Some 1
    ensures match x                             # error E0240: `None`
        Some y -> y > 0
