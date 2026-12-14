# `std.collection.set`'s lemmas, used from outside the module, where its functions
# are sealed: membership after each function, counts through `Seq.len`, the
# order of `list.from`, and `ext`, by which sets with the same members are
# equal, whatever order their elements were put in; and `range`, whose
# bounds must be in order.
module set_lemmas

import std.collection.list
import std.collection.set (Set, insert, remove, member, union, intersection, difference)
import std.collection.set

lemma has_inserted x s : x~a, s~Set a
    ensures member x (insert x s)
    proof
        have set.member_insert x x s

lemma not_removed x s : x~a, s~Set a
    ensures not (member x (remove x s))
    proof
        have set.member_remove x x s

lemma grows x s : x~a, s~Set a, not (member x s)
    ensures Seq.len (insert x s) == Seq.len s + 1
    proof
        have set.len_insert x s

lemma shrinks x s : x~a, s~Set a, member x s
    ensures Seq.len (remove x s) + 1 == Seq.len s
    proof
        have set.len_remove x s

lemma in_order s : s~Set a
    ensures list.sorted (list.from s)
    proof
        have set.list_from_sorted s

lemma listed x s : x~a, s~Set a
    ensures contains (list.from s) x == member x s
    proof
        have set.list_from_member x s

lemma both x s t : x~a, s~Set a, t~Set a, member x (intersection s t)
    ensures member x (union s t) and not (member x (difference s t))
    proof
        have set.member_intersection x s t
        have set.member_union x s t
        have set.member_difference x s t

lemma smallest x s : x~a, s~Set a, member x s
    ensures match set.min s
        Some m -> m <= x
        None   -> False
    proof
        have set.min_member x s

lemma largest x s : x~a, s~Set a, member x s
    ensures match set.max s
        Some m -> x <= m and member m s
        None   -> False
    proof
        have set.max_member x s

# Two orders of insertion have the same members.
lemma same_members x y s : x~a, y~a, s~Set a
    ensures forall w : w~a, member w (insert x (insert y s)) == member w (insert y (insert x s))
    proof
        have set.member_insert w x (insert y s)
        have set.member_insert w y s
        have set.member_insert w y (insert x s)
        have set.member_insert w x s

# So they are the same set.
lemma insert_commutes x y s : x~a, y~a, s~Set a
    ensures insert x (insert y s) == insert y (insert x s)
    proof
        have same_members x y s
        have set.ext (insert x (insert y s)) (insert y (insert x s))

lemma union_commutes s t : s~Set a, t~Set a
    ensures union s t == union t s
    proof
        have union_members s t
        have set.ext (union s t) (union t s)

lemma union_members s t : s~Set a, t~Set a
    ensures forall w : w~a, member w (union s t) == member w (union t s)
    proof
        have set.member_union w s t
        have set.member_union w t s

# Without `len_insert`, `Seq.len` of a set is sealed: nothing is known.
lemma grows_unproved x s : x~a, s~Set a, not (member x s)
    ensures Seq.len (insert x s) == Seq.len s + 1
    proof
        auto

# `range lo hi s` leaves out `hi`.
lemma without_hi lo hi s : lo~a, hi~a, s~Set a, lo <= hi
    ensures not (member hi (set.range lo hi s))
    proof
        have set.member_range hi lo hi s
        have refl hi

# `range` needs its bounds in order.
fn between lo hi s -> r : lo~Int, hi~Int, s~Set Int, r~Set Int
    set.range lo hi s

fn ordered lo hi s -> r : lo~Int, hi~Int, s~Set Int, r~Set Int
    if lo <= hi then set.range lo hi s else set.empty
