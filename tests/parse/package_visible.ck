# `internal` where `export` goes, with the same modifiers; both on one
# declaration, in either order, is one error at the second.
module package_visible

internal fn twice x -> y : x~Int, y~Int
    x + x

internal abstract record Token
    id~Nat

internal transparent fn thrice x -> y : x~Int, y~Int
    x + x + x

internal export fn both x -> y : x~Int, y~Int
    x

export internal fn both_again x -> y : x~Int, y~Int
    x

internal abstract fn not_a_type x -> y : x~Int, y~Int
    x

internal transparent lemma not_a_fn x : x~Int
    ensures x == x
