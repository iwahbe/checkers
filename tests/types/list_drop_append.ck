# Dropping the front of an append, and the first element after a
# drop, follow from lemmas in `std.collection.list` for any element type.
module list_drop_append

import std.collection.list

fn drop_after l r -> s : l~List a, r~List a, s~List a, s == r
    have list.drop_append l r
    drop (len l) (l ++ r)

fn drop_inside n l r -> s : n~Nat, l~List a, r~List a, n <= len l, s~List a, s == drop n l ++ r
    have list.drop_append_within n l r
    drop n (l ++ r)

fn head_after l y r -> s : l~List a, y~a, r~List a, s~Option a, s == Some y
    have list.drop_append l (y :: r)
    list.head (drop (len l) (l ++ (y :: r)))

lemma drop_has_head i xs : i~Nat, xs~List a, i <= len xs, list.head (drop i xs) != None
    ensures i < len xs
    proof
        have list.head_drop i xs

fn drop_beyond n l r -> s : n~Nat, l~List a, r~List a, n >= len l, n <= len l + len r, s~List a,
                            s == drop (n - len l) r
    have list.drop_append_past n l r
    drop n (l ++ r)
