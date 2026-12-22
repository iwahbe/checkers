# set.ck — sorted sets, uniquely represented.
# A set is a treap (`std.collection.treap`) of its elements, each with the value `()`:
# a search tree by `Ord` and a heap by priority, where an element `x`'s
# priority is `(hash x, x)`. Different elements have different priorities,
# so the elements alone decide the tree's shape, and `==`, which compares
# structure, is set equality whatever order the elements were put in. The
# tree is kept as the path from its smallest element up to its root, so
# `uncons` takes amortized constant time. Costs are expected, for inputs
# that don't depend on the hash (Seidel and Aragon, *Randomized search
# trees*, 1996; Blelloch and Reid-Miller, *Fast set operations using
# treaps*, 1998).
module std.collection.set

import std.core (Bool, Eq, Option, Some, None, Ord, Unit, not, refl, size, total)
import std.seq (Seq, contains)
import std.collection.list (List)
import std.string (String)
import std.hash (Hash)
import std.collection.list
import std.string (Debug, debug)
import std.string as string
import std.collection.treap (Tree)
import std.collection.treap

# A set of values of type `a`, in their order. Built only by this module's
# functions, from trees of its elements.
export abstract enum Set a : Ord a, Hash a
    Set t : t~Tree a Unit

# Two sets compare with `==` element by element.
instance Eq (Set a) : Eq a

# Taken apart from the smallest element.
instance Seq (Set a)
    type Elem = a
    type Piece = Set a
    fn uncons s
        match s
            Set t ->
                match treap.pop t
                    Some (x, _, rest) -> Some (x, Set rest)
                    None              -> None
    # The count the tree keeps.
    fn len s
        match s
            Set t -> treap.len t
    # From the count, without walking.
    fn at_least n s
        match s
            Set t -> treap.len t >= n
    # By its search.
    fn contains s x
        member x s
    lemma contains_uncons s x
        proof
            have treap.pop_get x (tree s)
            have treap.has_get x (tree s)
            match treap.pop (tree s)
                Some (_, _, rest) -> have treap.has_get x rest
                None              -> auto
    # By its search: an element is in a set once or not at all.
    fn count s x
        have treap.pop_get x (tree s)
        have treap.has_get x (tree s)
        if member x s then 1 else 0
    lemma count_uncons s x
        proof
            have treap.pop_get x (tree s)
            have treap.has_get x (tree s)
            have refl x
            match treap.pop (tree s)
                Some (_, _, rest) -> have treap.has_get x rest
                None              -> auto
    # The first `n` elements and the others, both sets: the tree cut by
    # rank, in expected O(log n).
    fn split_at n s
        match s
            Set t ->
                match treap.split_at n t
                    (lo, hi) -> (Set lo, Set hi)

# Shown as `{1, 2, 3}`, in increasing order.
instance Debug (Set a)
    fn debug s
        match s
            x :: rest -> string.concat ("{" :: Debug.debug x :: shown rest) ++ "}"
            []        -> "{}"

# Each element of `s` after a comma, as `debug` shows it.
fn shown s -> r : s~Set a, r~List String
    match s
        x :: rest -> ", " :: debug x :: shown rest
        []        -> []

# ── Sets ──────────────────────────────────────────────────────────────────────

# The tree of a set.
fn tree s -> t : Ord a, Hash a, s~Set a, t~Tree a Unit
    match s
        Set t -> t

# The set with no elements.
export fn empty -> s : Ord a, Hash a, s~Set a
    Set treap.empty

# The set of one element.
export fn singleton x -> s : Ord a, Hash a, x~a, s~Set a
    Set (treap.singleton x ())

# Whether `x` is an element of `s`.
export fn member x s -> r : Ord a, Hash a, x~a, s~Set a, r~Bool
    treap.has x (tree s)

# `s` with `x`.
export fn insert x s -> r : Ord a, Hash a, x~a, s~Set a, r~Set a
    if member x s then s else Set (treap.insert x () (tree s))

# `s` without `x`.
export fn remove x s -> r : Ord a, Hash a, x~a, s~Set a, r~Set a
    Set (treap.remove x (tree s))

# The smallest element, if there is one.
export fn min s -> r : s~Set a, r~Option a
    match treap.first (tree s)
        Some (x, _) -> Some x
        None        -> None

# The largest element, if there is one.
export fn max s -> r : s~Set a, r~Option a
    match treap.last (tree s)
        Some (x, _) -> Some x
        None        -> None

# The set of the elements of any sequence: at most as many as it has. One
# in increasing order (repeats allowed) takes time linear in its length;
# any other, O(n log n).
export fn from xs -> s : Seq t, xs~t, s~Set (Seq.Elem t), Seq.len s <= Seq.len xs
    Set (treap.from (units (list.from xs)))

# The elements of `s` or `t`.
export fn union s t -> r : Ord a, Hash a, s~Set a, t~Set a, r~Set a
    Set (treap.union_with keep (tree s) (tree t))

# The elements of both `s` and `t`.
export fn intersection s t -> r : Ord a, Hash a, s~Set a, t~Set a, r~Set a
    Set (treap.inter_with keep (tree s) (tree t))

# The elements of `s` not in `t`.
export fn difference s t -> r : Ord a, Hash a, s~Set a, t~Set a, r~Set a
    Set (treap.difference (tree s) (tree t))

# The elements of `s` before `x`, whether `x` is one, and those after it.
export fn split x s -> r : Ord a, Hash a, x~a, s~Set a, r~(Set a, Bool, Set a)
    match treap.split x (tree s)
        (lo, found, hi) -> (Set lo, found != None, Set hi)

# The elements of `s` from `lo` up to `hi`, `lo` included and `hi` not,
# for `lo` before `hi` or equal to it: `range a b` and `range b c` share no
# element, and together are `range a c`.
export fn range lo hi s -> r : Ord a, Hash a, lo~a, hi~a, s~Set a, lo <= hi, r~Set a
    Set (treap.range lo hi (tree s))

# The set of the keys of a tree.
internal fn of_tree t -> s : Ord a, Hash a, t~Tree a Unit, s~Set a
    Set t

# A set's value at an element where two sets both have it.
fn keep x d e -> r : x~a, d~Unit, e~Unit, r~Unit
    ()

# Each element with the value `()`.
fn units xs -> ps : xs~List a, ps~List (a, Unit), Seq.len ps == Seq.len xs
    match xs
        x :: rest -> (x, ()) :: units rest
        []        -> []

# ── What the functions do ─────────────────────────────────────────────────────

# Nothing is an element of the empty set.
export lemma member_empty x : Ord a, Hash a, x~a
    ensures not (member x empty)
    proof
        have treap.has_get x (tree empty)
        have treap.get_empty x Unit

# The one element of `singleton y` is `y`.
export lemma member_singleton x y : Ord a, Hash a, x~a, y~a
    ensures member x (singleton y) == (x == y)
    proof
        have treap.has_get x (tree (singleton y))
        have treap.get_singleton x y ()

# `insert y s` has the elements of `s` and `y`.
export lemma member_insert x y s : Ord a, Hash a, x~a, y~a, s~Set a
    ensures member x (insert y s) == (x == y or member x s)
    proof
        have treap.has_get x (tree s)
        have treap.has_get x (treap.insert y () (tree s))
        have treap.get_insert x y () (tree s)
        have treap.has_get y (tree s)

# `remove y s` has the elements of `s` but `y`.
export lemma member_remove x y s : Ord a, Hash a, x~a, y~a, s~Set a
    ensures member x (remove y s) == (x != y and member x s)
    proof
        have treap.has_get x (tree s)
        have treap.has_get x (treap.remove y (tree s))
        have treap.get_remove x y (tree s)

# The elements of `of_tree t` are the keys of `t`.
internal lemma member_of_tree x t : Ord a, Hash a, x~a, t~Tree a Unit
    ensures member x (of_tree t) == treap.has x t
    proof
        auto

# Inserting an element that isn't there adds one to the count.
export lemma len_insert x s : Ord a, Hash a, x~a, s~Set a
    ensures Seq.len (insert x s) == if member x s then Seq.len s else Seq.len s + 1
    proof
        have treap.len_insert x () (tree s)

# Removing an element that is there takes one off the count.
export lemma len_remove x s : Ord a, Hash a, x~a, s~Set a
    ensures Seq.len (remove x s) + (if member x s then 1 else 0) == Seq.len s
    proof
        have treap.len_remove x (tree s)

# A union has the elements of either set.
export lemma member_union x s t : Ord a, Hash a, x~a, s~Set a, t~Set a
    ensures member x (union s t) == (member x s or member x t)
    proof
        have treap.has_get x (tree s)
        have treap.has_get x (tree t)
        have treap.has_get x (tree (union s t))
        have treap.get_union_with x keep (tree s) (tree t)

# An intersection has the elements of both sets.
export lemma member_intersection x s t : Ord a, Hash a, x~a, s~Set a, t~Set a
    ensures member x (intersection s t) == (member x s and member x t)
    proof
        have treap.has_get x (tree s)
        have treap.has_get x (tree t)
        have treap.has_get x (tree (intersection s t))
        have treap.get_inter_with x keep (tree s) (tree t)

# A difference has the elements of the first set not in the second.
export lemma member_difference x s t : Ord a, Hash a, x~a, s~Set a, t~Set a
    ensures member x (difference s t) == (member x s and not (member x t))
    proof
        have treap.has_get x (tree s)
        have treap.has_get x (tree (difference s t))
        have treap.get_difference x (tree s) (tree t)

# `split v s` has the elements before `v`, whether `v` is one, and those
# after it.
export lemma member_split x v s : Ord a, Hash a, x~a, v~a, s~Set a
    ensures match split v s
        (lo, found, hi) -> member x lo == (member x s and x < v) and found == member v s and
                           member x hi == (member x s and v < x)
    proof
        have treap.get_split x v (tree s)
        have treap.has_get x (tree s)
        have treap.has_get v (tree s)
        match treap.split v (tree s)
            (lo, found, hi) ->
                have treap.has_get x lo
                have treap.has_get x hi

# `range lo hi s` has the elements of `s` from `lo` up to `hi`, not
# including `hi`.
export lemma member_range x lo hi s : Ord a, Hash a, x~a, lo~a, hi~a, s~Set a, lo <= hi
    ensures member x (range lo hi s) == (lo <= x and x < hi and member x s)
    proof
        have treap.has_get x (tree s)
        have treap.has_get x (treap.range lo hi (tree s))
        have treap.get_range x lo hi (tree s)

# `from xs` has the elements of `xs`.
export lemma member_from x xs : Seq t, Ord (Seq.Elem t), Hash (Seq.Elem t), x~Seq.Elem t, xs~t
    ensures member x (from xs) == contains (list.from xs) x
    proof
        let ps = units (list.from xs)
        have treap.get_from x ps
        have treap.has_get x (treap.from ps)
        have lookup_some x (list.reverse ps)
        have list.keys_reverse ps
        have list.contains_reverse (list.keys ps) x
        have keys_units (list.from xs)

# A key is in a list of pairs where looking it up finds a value.
lemma lookup_some x ps : Eq a, x~a, ps~List (a, Unit)
    ensures (list.lookup x ps != None) == contains (list.keys ps) x
    proof
        match ps
            _ :: rest -> have lookup_some x rest
            []        -> auto

# The keys of `units xs` are `xs`.
lemma keys_units xs : xs~List a
    ensures list.keys (units xs) == xs
    proof
        match xs
            _ :: rest -> have keys_units rest
            []        -> auto

# `min s` is an element of `s` before or with every other; it is `None`
# only for the empty set.
export lemma min_member x s : x~a, s~Set a
    ensures match min s
        None   -> not (member x s)
        Some m -> member m s and (member x s implies m <= x)
    proof
        have treap.first_get x (tree s)
        have treap.has_get x (tree s)
        match treap.first (tree s)
            Some (m, _) -> have treap.has_get m (tree s)
            None        -> auto

# `max s` is an element of `s` after or with every other; it is `None`
# only for the empty set.
export lemma max_member x s : x~a, s~Set a
    ensures match max s
        None   -> not (member x s)
        Some m -> member m s and (member x s implies x <= m)
    proof
        have treap.last_get x (tree s)
        have treap.has_get x (tree s)
        match treap.last (tree s)
            Some (m, _) -> have treap.has_get m (tree s)
            None        -> auto

# `uncons` gives the smallest element and the set of the others.
lemma uncons_member w s : Ord a, Hash a, w~a, s~Set a
    ensures match Seq.uncons s
        None           -> not (member w s)
        Some (x, rest) -> member w s == (w == x or member w rest) and (member w rest implies x < w)
    proof
        have treap.pop_get w (tree s)
        have treap.has_get w (tree s)
        match treap.pop (tree s)
            Some (_, _, rest) -> have treap.has_get w rest
            None              -> auto

# The list of a set's elements has the set's elements.
export lemma list_from_member x s : x~a, s~Set a
    ensures contains (list.from s) x == member x s
    proof
        decreasing size s
        have uncons_member x s
        match Seq.uncons s
            Some (y, rest) ->
                have list.from s == y :: list.from rest
                have list_from_member x rest
            None           -> have list.from s == []

# The list of a set's elements is in increasing order.
export lemma list_from_sorted s : s~Set a
    ensures list.sorted (list.from s)
    proof
        decreasing size s
        match Seq.uncons s
            Some (x, rest) ->
                have list.from s == x :: list.from rest
                have list_from_sorted rest
                match list.from rest
                    y :: _ ->
                        have list_from_member y rest
                        have uncons_member y s
                        have total x y
                    []     -> auto
            None           -> auto

# Sets with the same members are equal (`==`): a set's form is decided by
# its elements.
export lemma ext s t : Ord a, Hash a, s~Set a, t~Set a, same: forall w : w~a, member w s == member w t
    ensures s == t
    proof
        have same_get s t
        have treap.ext (tree s) (tree t)
        match s
            Set _ ->
                match t
                    Set _ -> auto

# Sets with the same members have trees with the same values: `()`.
lemma same_get s t : Ord a, Hash a, s~Set a, t~Set a, same: forall w : w~a, member w s == member w t
    ensures forall w : w~a, treap.get w (tree s) == treap.get w (tree t)
    proof
        have same w
        have treap.has_get w (tree s)
        have treap.has_get w (tree t)
