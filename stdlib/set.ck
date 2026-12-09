# set.ck — sorted sets, uniquely represented.
# A set is a treap: a search tree by `Ord` and a heap by priority, where an
# element `x`'s priority is `(hash x, x)`. Different elements have different
# priorities, so the elements alone decide the tree's shape, and `==`, which
# compares structure, is set equality whatever order the elements were put
# in. The tree is kept as the path from its smallest element up to its root,
# so `uncons` takes amortized constant time. Costs are expected, for inputs
# that don't depend on the hash (Seidel and Aragon, *Randomized search
# trees*, 1996; Blelloch and Reid-Miller, *Fast set operations using
# treaps*, 1998).
module std.set

import std.hash (Hash, hash)
import std.list
import std.string (Debug, debug)
import std.string as string

# A set of values of type `a`, in their order. Built only by this module's
# functions, so it is always the path from the smallest element of a treap
# of its elements, with their count.
export abstract enum Set a : Ord a, Hash a
    Set n z : n~Nat, z~Node a, canonical n z

# Two sets compare with `==` element by element.
instance Eq (Set a) : Eq a

# Taken apart from the smallest element: the step at the bottom of the
# path, whose right subtree's left spine becomes the bottom of the rest.
instance Seq (Set a)
    type Elem = a
    type Piece = Set a
    fn uncons s
        match s
            Set n z ->
                match z
                    Step x r up hx ->
                        have rest_canonical n x r up hx
                        have spine_size x r up
                        Some (x, Set (n - 1) (spine r up))
                    _              -> None
    # The count kept beside the path.
    fn len s
        match s
            Set n _ -> n
    # From the count, without walking.
    fn at_least n s
        match s
            Set m _ -> m >= n
    # The first `n` elements and the others, both sets: the tree cut by
    # rank, from the sizes its nodes record, in expected O(log n).
    fn split_at n s
        match s
            Set m z ->
                have root_ok s
                let t = tree z
                have ok_bare t None None None
                have weight_count t
                let c = rank n t
                have rank_ok n t None None None
                have ok_bare c.lo None None None
                have ok_bare c.hi None None None
                have weight_count c.lo
                have weight_count c.hi
                have rank_size n t
                have close_spine t Leaf
                match z
                    Step x _ _ _ ->
                        have spine_le x c.hi Leaf t Leaf
                        have make_size c.hi s
                        (make c.lo, make c.hi)
                    _            -> (make c.lo, make c.hi)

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

# The set with no elements.
export fn empty -> s : Ord a, Hash a, s~Set a
    make Leaf

# The set of one element.
export fn singleton x -> s : Ord a, Hash a, x~a, s~Set a
    make (node Leaf x Leaf (hash x))

# Whether `x` is an element of `s`.
export fn member x s -> r : Ord a, Hash a, x~a, s~Set a, r~Bool
    match s
        Set _ z -> seek x z

# `s` with `x`.
export fn insert x s -> r : Ord a, Hash a, x~a, s~Set a, r~Set a
    if member x s
        s
    else
        let t = root s
        have root_ok s
        have member_has x s
        have ins_ok x t None None None
        have ins_count x t None None None
        make (ins x (hash x) t)

# `s` without `x`.
export fn remove x s -> r : Ord a, Hash a, x~a, s~Set a, r~Set a
    if member x s
        let t = root s
        have root_ok s
        have member_has x s
        have del_ok x t None None None
        have del_count x t None None None
        make (del x t)
    else
        s

# The smallest element, if there is one.
export fn min s -> r : s~Set a, r~Option a
    match s
        Set _ z -> first z

# The largest element, if there is one.
export fn max s -> r : s~Set a, r~Option a
    match s
        Set _ z -> peak z

# The set of the elements of any sequence. One in increasing order
# (repeats allowed) takes time linear in its length; any other,
# O(n log n).
export fn from xs -> s : Seq t, xs~t, s~Set (Seq.Elem t)
    let ys = dedupe (list.from xs)
    if chain None ys
        have build_all ys
        make (build (list.length ys) ys).tree
    else
        insert_all ys empty

# The elements of `s` or `t`.
export fn union s t -> r : Ord a, Hash a, s~Set a, t~Set a, r~Set a
    have root_ok s
    have root_ok t
    let m = tree_union (root s) (root t)
    have union_ok (root s) (root t) None None None
    make m

# The elements of both `s` and `t`.
export fn intersection s t -> r : Ord a, Hash a, s~Set a, t~Set a, r~Set a
    have root_ok s
    have root_ok t
    let m = tree_inter (root s) (root t)
    have inter_ok (root s) (root t) None None None
    make m

# The elements of `s` not in `t`.
export fn difference s t -> r : Ord a, Hash a, s~Set a, t~Set a, r~Set a
    have root_ok s
    have root_ok t
    let m = tree_diff (root s) (root t)
    have diff_ok (root s) (root t) None None None
    make m

# The elements of `s` before `x`, whether `x` is one, and those after it.
export fn split x s -> r : Ord a, Hash a, x~a, s~Set a, r~(Set a, Bool, Set a)
    have root_ok s
    let c = cut x (root s)
    have split_ok x (root s) None None None
    have widen_hi c.lo x None None None
    have widen_lo c.hi x None None None
    (make c.lo, c.found, make c.hi)

# The elements of `s` from `lo` up to `hi`, `lo` included and `hi` not,
# for `lo` before `hi` or equal to it: `range a b` and `range b c` share no
# element, and together are `range a c`.
export fn range lo hi s -> r : Ord a, Hash a, lo~a, hi~a, s~Set a, lo <= hi, r~Set a
    have root_ok s
    make (range_tree lo hi (root s))

# ── What the functions do ─────────────────────────────────────────────────────

# Nothing is an element of the empty set.
export lemma member_empty x : Ord a, Hash a, x~a
    ensures not (member x empty)
    proof
        auto

# The one element of `singleton y` is `y`.
export lemma member_singleton x y : Ord a, Hash a, x~a, y~a
    ensures member x (singleton y) == (x == y)
    proof
        have member_has x (singleton y)

# `insert y s` has the elements of `s` and `y`.
export lemma member_insert x y s : Ord a, Hash a, x~a, y~a, s~Set a
    ensures member x (insert y s) == (x == y or member x s)
    proof
        have root_ok s
        have member_has x s
        have member_has x (insert y s)
        have insert_root y s
        have ins_has x y (root s) None None None

# `remove y s` has the elements of `s` but `y`.
export lemma member_remove x y s : Ord a, Hash a, x~a, y~a, s~Set a
    ensures member x (remove y s) == (x != y and member x s)
    proof
        have root_ok s
        have member_has x s
        have member_has x (remove y s)
        have remove_root y s
        have del_has x y (root s) None None None

# Inserting an element that isn't there adds one to the count.
export lemma len_insert x s : Ord a, Hash a, x~a, s~Set a
    ensures Seq.len (insert x s) == if member x s then Seq.len s else Seq.len s + 1
    proof
        have member_has x s
        have root_ok s
        have root_ok (insert x s)
        have insert_root x s
        have ins_ok x (root s) None None None
        if member x s
            auto
        else
            have ins_count x (root s) None None None

# Removing an element that is there takes one off the count.
export lemma len_remove x s : Ord a, Hash a, x~a, s~Set a
    ensures Seq.len (remove x s) == if member x s then Seq.len s - 1 else Seq.len s
    proof
        have member_has x s
        have root_ok s
        have root_ok (remove x s)
        have remove_root x s
        have del_count x (root s) None None None

# A union has the elements of either set.
export lemma member_union x s t : Ord a, Hash a, x~a, s~Set a, t~Set a
    ensures member x (union s t) == (member x s or member x t)
    proof
        have root_ok s
        have root_ok t
        have union_ok (root s) (root t) None None None
        have union_has x (root s) (root t) None None None
        have member_has x s
        have member_has x t
        have union s t == make (tree_union (root s) (root t))
        have member_has x (union s t)

# An intersection has the elements of both sets.
export lemma member_intersection x s t : Ord a, Hash a, x~a, s~Set a, t~Set a
    ensures member x (intersection s t) == (member x s and member x t)
    proof
        have root_ok s
        have root_ok t
        have inter_ok (root s) (root t) None None None
        have inter_has x (root s) (root t) None None None
        have member_has x s
        have member_has x t
        have intersection s t == make (tree_inter (root s) (root t))
        have member_has x (intersection s t)

# A difference has the elements of the first set not in the second.
export lemma member_difference x s t : Ord a, Hash a, x~a, s~Set a, t~Set a
    ensures member x (difference s t) == (member x s and not (member x t))
    proof
        have root_ok s
        have root_ok t
        have diff_ok (root s) (root t) None None None
        have diff_has x (root s) (root t) None None None
        have member_has x s
        have member_has x t
        have difference s t == make (tree_diff (root s) (root t))
        have member_has x (difference s t)

# `split v s` has the elements before `v`, whether `v` is one, and those
# after it.
export lemma member_split x v s : Ord a, Hash a, x~a, v~a, s~Set a
    ensures match split v s
        (lo, found, hi) -> member x lo == (member x s and x < v) and found == member v s and
                           member x hi == (member x s and v < x)
    proof
        have split_member x v s
        have cut_has x v s
        have split_found v s

# `range lo hi s` has the elements of `s` from `lo` up to `hi`, not
# including `hi`.
export lemma member_range x lo hi s : Ord a, Hash a, x~a, lo~a, hi~a, s~Set a, lo <= hi
    ensures member x (range lo hi s) == (lo <= x and x < hi and member x s)
    proof
        have root_ok s
        have member_has x s
        have member_has x (range lo hi s)
        have range lo hi s == make (range_tree lo hi (root s))
        have range_has x lo hi (root s)

# `from xs` has the elements of `xs`.
export lemma member_from x xs : Seq t, Ord (Seq.Elem t), Hash (Seq.Elem t), x~Seq.Elem t, xs~t
    ensures member x (from xs) == list.contains (list.from xs) x
    proof
        let ys = dedupe (list.from xs)
        have dedupe_has x (list.from xs)
        if chain None ys
            let b = build (list.length ys) ys
            have build_all ys
            have build_has x (list.length ys) ys None
            have from xs == make b.tree
            have member_has x (make b.tree)
        else
            have insert_all_member x ys empty
            have from xs == insert_all ys empty

# `min s` is an element of `s` before or with every other; it is `None`
# only for the empty set.
export lemma min_member x s : x~a, s~Set a
    ensures match min s
        None   -> not (member x s)
        Some m -> member m s and (member x s implies m <= x)
    proof
        have uncons_member x s
        match s
            Set n z ->
                match z
                    Step y r up hy ->
                        have uncons_member y s
                        have cmp x y
                    _              -> auto

# `max s` is an element of `s` after or with every other; it is `None`
# only for the empty set.
export lemma max_member x s : x~a, s~Set a
    ensures match max s
        None   -> not (member x s)
        Some m -> member m s and (member x s implies x <= m)
    proof
        have member_has x s
        have root_ok s
        match s
            Set n z ->
                have has_close x z Leaf
                have peak_has x z Leaf
                match peak z
                    Some m ->
                        have member_has m s
                        have has_close m z Leaf
                    None   -> auto

# The list of a set's elements has the set's elements.
export lemma list_from_member x s : x~a, s~Set a
    ensures list.contains (list.from s) x == member x s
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
        have root_ok s
        have root_ok t
        have same_trees s t
        have unique (root s) (root t) None None None
        match s
            Set n z ->
                match t
                    Set m y -> have count_close z Leaf

# ── Treaps ────────────────────────────────────────────────────────────────────

# A treap's nodes, and the steps of a path up one. `Branch l x r n` holds
# `x` with the smaller elements in `l`, the larger in `r`, and the size `n`
# of the subtree; `Step x r up` holds `x`, the subtree `r` to its right and
# the rest of the path. `Leaf` is the empty tree, and the end of a path.
enum Node a
    Leaf
    Branch l x r n h : l~Node a, x~a, r~Node a, n~Nat, h~Nat
    Step x r up h    : x~a, r~Node a, up~Node a, h~Nat

# A tree with `l` and `r` under `x`, recording its size.
fn node l x r h -> t : l~Node a, x~a, r~Node a, h~Nat, t~Node a
    Branch l x r (weight l + weight r + 1) h

# The number of elements of a tree, as its root records it.
fn weight t -> n : t~Node a, n~Nat
    match t
        Branch _ _ _ n _ -> n
        _                -> 0

# `x` comes strictly before `y`.
fn lt x y -> r : Ord a, x~a, y~a, r~Bool
    not (le y x)

# The priority `(hx, x)` is below `(hy, y)`: by hash, then by `Ord`. Code
# compares the hashes nodes keep; proofs, those of the elements.
fn prio_lt hx x hy y -> r : Ord a, hx~Nat, x~a, hy~Nat, y~a, r~Bool
    hx < hy or (hx == hy and lt x y)

# `x`'s priority is below `y`'s: priorities are `(hash x, x)`.
fn below x y -> r : Ord a, Hash a, x~a, y~a, r~Bool
    prio_lt (hash x) x (hash y) y

# `x` comes after the lower bound `lo`, if there is one.
fn after lo x -> r : Ord a, lo~Option a, x~a, r~Bool
    match lo
        Some b -> lt b x
        None   -> True

# `x` comes before the upper bound `hi`, if there is one.
fn before x hi -> r : Ord a, x~a, hi~Option a, r~Bool
    match hi
        Some b -> lt x b
        None   -> True

# `x`'s priority is below `top`'s, if there is one.
fn under x top -> r : Ord a, Hash a, x~a, top~Option a, r~Bool
    match top
        Some p -> below x p
        None   -> True

# The root's priority, if there is a root, is below `top`'s.
fn root_under t top -> r : Ord a, Hash a, t~Node a, top~Option a, r~Bool
    match t
        Branch _ x _ _ hx -> under x top
        _                 -> True

# `t` is a treap of elements between `lo` and `hi` whose priorities are
# below `top`'s: a search tree by `Ord` and a heap by priority, each node
# recording its size.
fn ok t lo hi top -> r : Ord a, Hash a, t~Node a, lo~Option a, hi~Option a, top~Option a, r~Bool
    match t
        Leaf              -> True
        Branch l x r n hx -> after lo x and before x hi and under x top and n == weight l + weight r + 1 and hx == hash x and
                          ok l lo (Some x) (Some x) and ok r (Some x) hi (Some x)
        Step _ _ _ _      -> False

# Whether `w` is an element of a tree, or of a path and its subtrees.
fn has w t -> r : Eq a, w~a, t~Node a, r~Bool
    match t
        Leaf              -> False
        Branch l x r _ hx -> w == x or has w l or has w r
        Step x r up hx    -> w == x or has w r or has w up

# How many elements a tree or a path holds.
fn count t -> n : t~Node a, n~Nat
    match t
        Leaf             -> 0
        Branch l _ r _ _ -> 1 + count l + count r
        Step _ r up _    -> 1 + count r + count up

# A tree: no steps in it, and each node recording its size.
fn bare t -> r : t~Node a, r~Bool
    match t
        Leaf             -> True
        Branch l _ r n _ -> n == weight l + weight r + 1 and bare l and bare r
        Step _ _ _ _     -> False

# Whether `w` is in the search tree `t`, by comparing on the way down.
fn find w t -> r : Ord a, w~a, t~Node a, r~Bool
    match t
        Branch l x r _ hx ->
            if le w x
                if le x w then True else find w l
            else
                find w r
        _                 -> False

# ── Orders ────────────────────────────────────────────────────────────────────

# What `Ord` says of two elements.
lemma cmp x y : Ord a, x~a, y~a
    ensures (le x y or le y x) and le x x and le y y and (le x y and le y x implies x == y)
    proof
        have total x y
        have refl x
        have refl y
        if le x y and le y x
            have antisym x y
        else
            auto

# `trans`, for any three elements.
lemma le_trans_if x y z : Ord a, x~a, y~a, z~a
    ensures le x y and le y z implies le x z
    proof
        if le x y and le y z
            have trans x y z
        else
            auto

# Coming strictly before is transitive.
lemma lt_trans x y z : Ord a, x~a, y~a, z~a, lt x y, lt y z
    ensures lt x z
    proof
        have total x y
        have total y z
        have trans x y z
        if le z x
            have trans z x y
        else
            auto

# `lt_trans`, for any three elements.
lemma lt_trans_if x y z : Ord a, x~a, y~a, z~a
    ensures lt x y and lt y z implies lt x z
    proof
        if lt x y and lt y z
            have lt_trans x y z
        else
            auto

# `x` before `y` and `y` before `x` can't both hold, nor `x` before `x`.
lemma lt_asym x y : Ord a, x~a, y~a
    ensures not (lt x y and lt y x) and not (lt x x)
    proof
        have total x y
        have refl x

# Priorities' order is transitive.
lemma below_trans x y z : Ord a, Hash a, x~a, y~a, z~a, below x y, below y z
    ensures below x z
    proof
        if hash x == hash y and hash y == hash z
            have lt_trans x y z
        else
            auto

# Two priorities can't each be below the other, nor one below itself.
lemma below_asym x y : Ord a, Hash a, x~a, y~a
    ensures not (below x y and below y x) and not (below x x)
    proof
        have lt_asym x y

# Different elements have different priorities.
lemma below_total x y : Ord a, Hash a, x~a, y~a, x != y
    ensures below x y or below y x
    proof
        have total x y
        if le x y and le y x
            have antisym x y
        else
            auto

# An element after one after `lo` is after `lo`.
lemma after_trans lo x y : Ord a, lo~Option a, x~a, y~a, after lo x, lt x y
    ensures after lo y
    proof
        match lo
            Some b -> have lt_trans b x y
            None   -> auto

# An element before one before `hi` is before `hi`.
lemma before_trans x y hi : Ord a, x~a, y~a, hi~Option a, lt x y, before y hi
    ensures before x hi
    proof
        match hi
            Some b -> have lt_trans x y b
            None   -> auto

# An element below one below `top` is below `top`.
lemma under_trans x y top : Ord a, Hash a, x~a, y~a, top~Option a, below x y, under y top
    ensures under x top
    proof
        match top
            Some p -> have below_trans x y p
            None   -> auto

# ── Bounds ────────────────────────────────────────────────────────────────────

# Every element of a treap is within its bounds.
lemma bound w t lo hi top : Ord a, Hash a, w~a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top, has w t
    ensures after lo w and before w hi and under w top
    proof
        match t
            Branch l x r _ hx ->
                if w == x
                    auto
                else if has w l
                    have bound w l lo (Some x) (Some x)
                    have before_trans w x hi
                    have under_trans w x top
                else
                    have bound w r (Some x) hi (Some x)
                    have after_trans lo x w
                    have under_trans w x top
            _                 -> auto

# `bound`, for any `w`.
lemma bound_if w t lo hi top : Ord a, Hash a, w~a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top
    ensures has w t implies after lo w and before w hi and under w top
    proof
        if has w t
            have bound w t lo hi top
        else
            auto

# A treap's node built again with `node` is the same node: its size is
# right.
lemma node_same t lo hi top : Ord a, Hash a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top
    ensures match t
        Branch l x r _ hx -> node l x r hx == t
        _                 -> True
    proof
        auto

# Treaps on either side of `x`, below its priority, under `x` make a treap.
lemma node_ok l x r lo hi top : Ord a, Hash a, l~Node a, x~a, r~Node a, lo~Option a, hi~Option a, top~Option a,
                                ok l lo (Some x) (Some x), ok r (Some x) hi (Some x), after lo x, before x hi, under x top
    ensures ok (node l x r (hash x)) lo hi top
    proof
        auto

# A node built with `node` has its element and its subtrees' elements.
lemma has_node w l x r h : Eq a, w~a, l~Node a, x~a, r~Node a, h~Nat
    ensures has w (node l x r h) == (w == x or has w l or has w r)
    proof
        auto

# A treap has no steps, and its sizes are right.
lemma ok_bare t lo hi top : Ord a, Hash a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top
    ensures bare t
    proof
        match t
            Branch l x r _ hx ->
                have ok_bare l lo (Some x) (Some x)
                have ok_bare r (Some x) hi (Some x)
            _                 -> auto

# A tree's recorded size is its count.
lemma weight_count t : t~Node a, bare t
    ensures weight t == count t
    proof
        match t
            Branch l _ r _ _ ->
                have weight_count l
                have weight_count r
            _                -> auto

# Searching finds exactly the elements.
lemma find_has w t lo hi top : Ord a, Hash a, w~a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top
    ensures find w t == has w t
    proof
        match t
            Branch l x r _ hx ->
                have refl x
                have total w x
                if le w x and le x w
                    have antisym w x
                else if le w x
                    have find_has w l lo (Some x) (Some x)
                    if has w r
                        have bound w r (Some x) hi (Some x)
                    else
                        auto
                else
                    have find_has w r (Some x) hi (Some x)
                    if has w l
                        have bound w l lo (Some x) (Some x)
                    else
                        auto
            _                 -> auto

# A tree's priority bound is only its root's.
lemma retop t lo hi top q : Ord a, Hash a, t~Node a, lo~Option a, hi~Option a, top~Option a, q~Option a,
                            ok t lo hi top, root_under t q
    ensures ok t lo hi q
    proof
        auto

# A treap below `p`'s priority is below any priority above `p`'s.
lemma raise t lo hi p q : Ord a, Hash a, t~Node a, lo~Option a, hi~Option a, p~a, q~Option a, ok t lo hi (Some p), under p q
    ensures ok t lo hi q
    proof
        match t
            Branch _ x _ _ hx -> have under_trans x p q
            _                 -> auto

# A treap is within a lower bound below its own.
lemma widen_lo t m lo hi top : Ord a, Hash a, t~Node a, m~a, lo~Option a, hi~Option a, top~Option a, ok t (Some m) hi top, after lo m
    ensures ok t lo hi top
    proof
        match t
            Branch l x r _ hx ->
                have after_trans lo m x
                have widen_lo l m lo (Some x) (Some x)
            _                 -> auto

# A treap is within an upper bound above its own.
lemma widen_hi t m lo hi top : Ord a, Hash a, t~Node a, m~a, lo~Option a, hi~Option a, top~Option a, ok t lo (Some m) top, before m hi
    ensures ok t lo hi top
    proof
        match t
            Branch l x r _ hx ->
                have before_trans x m hi
                have widen_hi r m (Some x) hi (Some x)
            _                 -> auto

# ── Paths ─────────────────────────────────────────────────────────────────────

# A path: steps up to `Leaf`.
fn path z -> r : z~Node a, r~Bool
    match z
        Leaf             -> True
        Step _ _ up _    -> path up
        Branch _ _ _ _ _ -> False

# `t`'s left spine as steps put onto the path `z`, down to `t`'s smallest
# element.
fn spine t z -> r : t~Node a, z~Node a, r~Node a
    match t
        Branch l x r _ hx -> spine l (Step x r z hx)
        _                 -> z

# The tree a path stands for, with `t` where the path starts.
fn close z t -> r : z~Node a, t~Node a, r~Node a
    match z
        Step x r up hx -> close up (node t x r hx)
        _              -> t

# The tree a path stands for.
fn tree z -> t : z~Node a, t~Node a
    close z Leaf

# The element at the start of a path, if any: what its focus is below.
fn first z -> r : z~Node a, r~Option a
    match z
        Step x _ _ hx -> Some x
        _             -> None

# `z` is the path from the smallest element of a treap of `n` elements.
fn canonical n z -> r : Ord a, Hash a, n~Nat, z~Node a, r~Bool
    path z and ok (tree z) None None None and spine (tree z) Leaf == z and count z == n

# Walking down a tree's left spine and back up gives the tree.
lemma close_spine t z : t~Node a, z~Node a, bare t
    ensures close (spine t z) Leaf == close z t
    proof
        match t
            Branch l x r _ hx -> have close_spine l (Step x r z hx)
            _                 -> auto

# Walking up a path and back down its left spine gives the path.
lemma spine_close z t : z~Node a, t~Node a, path z
    ensures spine (close z t) Leaf == spine t z
    proof
        match z
            Step x r up hx -> have spine_close up (node t x r hx)
            _              -> auto

# A spine put onto a path is a path, holding both's elements.
lemma spine_path t z : t~Node a, z~Node a, path z, bare t
    ensures path (spine t z) and count (spine t z) == count t + count z
    proof
        match t
            Branch l x r _ hx -> have spine_path l (Step x r z hx)
            _                 -> auto

# A spine put onto a path holds the elements of both.
lemma has_spine w t z : w~a, t~Node a, z~Node a, bare t
    ensures has w (spine t z) == (has w t or has w z)
    proof
        match t
            Branch l x r _ hx -> have has_spine w l (Step x r z hx)
            _                 -> auto

# A path's tree has the path's elements and its focus's.
lemma has_close w z t : w~a, z~Node a, t~Node a, path z
    ensures has w (close z t) == (has w z or has w t)
    proof
        match z
            Step x r up hx -> have has_close w up (node t x r hx)
            _              -> auto

# A path's tree holds the path's elements and its focus's.
lemma count_close z t : z~Node a, t~Node a, path z
    ensures count (close z t) == count z + count t
    proof
        match z
            Step x r up hx -> have count_close up (node t x r hx)
            _              -> auto

# Putting a step's right subtree's spine onto the rest of the path makes
# it smaller: what `uncons` does.
lemma spine_size w t z : w~a, t~Node a, z~Node a, bare t
    ensures size (spine t z) < size (Step w t z 0)
    proof
        match t
            Branch l x r _ hx -> have spine_size x l (Step x r z hx)
            _                 -> auto

# Where a path starts, its tree's elements are before the path's first
# element and below its priority.
lemma close_focus z t : Ord a, Hash a, z~Node a, t~Node a, path z, ok (close z t) None None None
    ensures ok t None (first z) (first z)
    proof
        match z
            Step x r up hx -> have close_focus up (node t x r hx)
            _              -> auto

# Another tree within the same bounds may be put where a path starts.
lemma close_replace z t u : Ord a, Hash a, z~Node a, t~Node a, u~Node a, path z,
                            ok (close z t) None None None, ok u None (first z) (first z)
    ensures ok (close z u) None None None
    proof
        match z
            Step x r up hx ->
                have close_focus up (node t x r hx)
                have close_replace up (node t x r hx) (node u x r hx)
            _              -> auto

# Whether `w` is in the tree the path `z` stands for, without building it:
# up the path while the next step's element is at most `w`, then down the
# subtree to the right.
fn seek w z -> r : Ord a, w~a, z~Node a, r~Bool
    match z
        Step x r up _ ->
            if le w x
                le x w
            else
                match up
                    Step y _ _ _ -> if le y w then seek w up else find w r
                    _            -> find w r
        _             -> False

# Searching a path finds exactly its elements.
lemma seek_has w z t : Ord a, Hash a, w~a, z~Node a, t~Node a, path z, ok (close z t) None None None
    ensures seek w z == has w z
    proof
        match z
            Step x r up hx ->
                have cmp w x
                have lt_asym w x
                have close_focus up (node t x r hx)
                have find_has w r (Some x) (first up) (Some x)
                have bound_if w r (Some x) (first up) (Some x)
                have above_path w up (node t x r hx)
                match up
                    Step y _ _ _ ->
                        have cmp w y
                        have lt_asym w y
                        have lt_trans_if w x y
                        have seek_has w up (node t x r hx)
                    _            -> auto
            _              -> auto

# Every element of a path is at least its first, and after its focus's.
lemma above_path w z t : Ord a, Hash a, w~a, z~Node a, t~Node a, path z, ok (close z t) None None None
    ensures match z
        Step y _ _ _ -> has w z implies le y w
        _            -> True
    proof
        match z
            Step y r up hy ->
                have refl y
                have close_focus up (node t y r hy)
                have bound_if w r (Some y) (first up) (Some y)
                have total y w
                if has w up
                    have path_after w y up (node t y r hy)
                else
                    auto
            _              -> auto

# Every element of a path comes after every element of its focus.
lemma path_after w v z t : Ord a, Hash a, w~a, v~a, z~Node a, t~Node a, path z, ok (close z t) None None None, has w z, has v t
    ensures lt v w
    proof
        match z
            Step y r up hy ->
                have close_focus z t
                have bound v t None (Some y) (Some y)
                have close_focus up (node t y r hy)
                have bound_if w r (Some y) (first up) (Some y)
                have lt_trans_if v y w
                if has w up
                    have path_after w v up (node t y r hy)
                else
                    auto
            _              -> auto

# Taking the smallest element off a set's path leaves the path of the rest.
lemma rest_canonical n x r up hx : Ord a, Hash a, n~Nat, x~a, r~Node a, up~Node a, hx~Nat, canonical n (Step x r up hx)
    ensures n >= 1 and bare r and canonical (n - 1) (spine r up)
    proof
        have close_focus up (node Leaf x r hx)
        have ok_bare r (Some x) (first up) (Some x)
        have close_spine r up
        have spine_path r up
        have widen_lo r x None (first up) (Some x)
        have raise r None (first up) x (first up)
        have close_replace up (node Leaf x r hx) r
        have spine_close up r

# ── Cutting, joining, putting in and taking out ───────────────────────────────

# A tree cut at an element: the elements before it, whether it was there,
# and those after it.
record Cut a
    lo~Node a
    found~Bool
    hi~Node a

# `t` cut at `v`, in time proportional to its depth.
fn cut v t -> c : Ord a, v~a, t~Node a, c~Cut a
    match t
        Branch l x r _ hx ->
            if le v x
                if le x v
                    Cut l True r
                else
                    let c = cut v l
                    Cut c.lo c.found (node c.hi x r hx)
            else
                let c = cut v r
                Cut (node l x c.lo hx) c.found c.hi
        _                 -> Cut Leaf False Leaf

# 1 for `True`, 0 for `False`.
fn bit b -> n : b~Bool, n~Nat
    if b then 1 else 0

# A cut has at most as many elements as the tree, whatever the tree.
lemma split_le v t : Ord a, v~a, t~Node a
    ensures count (cut v t).lo + count (cut v t).hi + bit (cut v t).found <= count t
    proof
        match t
            Branch l x r _ hx ->
                have split_le v l
                have split_le v r
            _                 -> auto

# A cut keeps every element.
lemma split_count v t : Ord a, v~a, t~Node a, bare t
    ensures count (cut v t).lo + count (cut v t).hi + bit (cut v t).found == count t
    proof
        match t
            Branch l x r _ hx ->
                if le v x and le x v
                    auto
                else if le v x
                    let c = cut v l
                    have cut v t == Cut c.lo c.found (node c.hi x r hx)
                    have split_count v l
                else
                    let c = cut v r
                    have cut v t == Cut (node l x c.lo hx) c.found c.hi
                    have split_count v r
            _                 -> auto

# A cut's pieces are treaps, on either side of where it was cut.
lemma split_ok v t lo hi top : Ord a, Hash a, v~a, t~Node a, lo~Option a, hi~Option a, top~Option a,
                               ok t lo hi top, after lo v, before v hi
    ensures ok (cut v t).lo lo (Some v) top and ok (cut v t).hi (Some v) hi top and (cut v t).found == has v t
    proof
        match t
            Branch l x r _ hx ->
                have refl x
                have total v x
                if le v x and le x v
                    have antisym v x
                    have raise l lo (Some x) x top
                    have raise r (Some x) hi x top
                else if le v x
                    let c = cut v l
                    have cut v t == Cut c.lo c.found (node c.hi x r hx)
                    have split_ok v l lo (Some x) (Some x)
                    have raise c.lo lo (Some v) x top
                    have node_ok c.hi x r (Some v) hi top
                    if has v r
                        have bound v r (Some x) hi (Some x)
                    else
                        auto
                else
                    let c = cut v r
                    have cut v t == Cut (node l x c.lo hx) c.found c.hi
                    have split_ok v r (Some x) hi (Some x)
                    have raise c.hi (Some v) hi x top
                    have node_ok l x c.lo lo (Some v) top
                    if has v l
                        have bound v l lo (Some x) (Some x)
                    else
                        auto
            _                 -> auto

# A cut's pieces hold the elements before and after where it was cut.
lemma split_has w v t lo hi top : Ord a, Hash a, w~a, v~a, t~Node a, lo~Option a, hi~Option a, top~Option a,
                                  ok t lo hi top
    ensures has w (cut v t).lo == (has w t and lt w v) and has w (cut v t).hi == (has w t and lt v w)
    proof
        match t
            Branch l x r _ hx ->
                have refl x
                have total v x
                have lt_asym w x
                have lt_asym v x
                have lt_asym w v
                have bound_if w l lo (Some x) (Some x)
                have bound_if w r (Some x) hi (Some x)
                if le v x and le x v
                    have antisym v x
                else if le v x
                    let c = cut v l
                    have cut v t == Cut c.lo c.found (node c.hi x r hx)
                    have split_has w v l lo (Some x) (Some x)
                    have lt_trans_if w v x
                    have lt_trans_if v x w
                else
                    let c = cut v r
                    have cut v t == Cut (node l x c.lo hx) c.found c.hi
                    have split_has w v r (Some x) hi (Some x)
                    have lt_trans_if w x v
                    have lt_trans_if v w x
            _                 -> auto

# The treap of `l`'s and `r`'s elements, for `l`'s all before `r`'s, in
# time proportional to their depths.
fn join l r -> t : Ord a, Hash a, l~Node a, r~Node a, t~Node a
    match l
        Branch a x b _ hx ->
            match r
                Branch c y d _ hy ->
                    if prio_lt hy y hx x
                        node a x (join b r) hx
                    else
                        node (join l c) y d hy
                _                 -> l
        _                 -> r

# A join holds the elements of both.
lemma join_has w l r : Ord a, Hash a, w~a, l~Node a, r~Node a, bare l, bare r
    ensures has w (join l r) == (has w l or has w r) and count (join l r) == count l + count r
    proof
        match l
            Branch a x b _ hx ->
                match r
                    Branch c y d _ hy ->
                        if prio_lt hy y hx x
                            have join_has w b r
                            have join l r == node a x (join b r) hx
                            have has_node w a x (join b r) hx
                        else
                            have join_has w l c
                            have join l r == node (join l c) y d hy
                            have has_node w (join l c) y d hy
                    _                 -> auto
            _                 -> auto

# Joining treaps on either side of `m` gives a treap.
lemma join_ok l r m lo hi top : Ord a, Hash a, l~Node a, r~Node a, m~a, lo~Option a, hi~Option a, top~Option a,
                                ok l lo (Some m) top, ok r (Some m) hi top, after lo m, before m hi
    ensures ok (join l r) lo hi top
    proof
        match l
            Branch a x b _ hx ->
                match r
                    Branch c y d _ hy ->
                        if below y x
                            have retop r (Some m) hi top (Some x)
                            have join_ok b r m (Some x) hi (Some x)
                            have before_trans x m hi
                        else
                            have lt_trans x m y
                            have lt_asym x y
                            have below_total x y
                            have retop l lo (Some m) top (Some y)
                            have join_ok l c m lo (Some y) (Some y)
                            have after_trans lo m y
                    _                 -> have widen_hi l m lo hi top
            _                 -> have widen_lo r m lo hi top

# `t` with `x`: down to where `x`'s priority is above the subtree's, then
# the subtree cut at `x`, under it.
fn ins x hx t -> u : Ord a, Hash a, x~a, hx~Nat, t~Node a, u~Node a
    match t
        Branch l y r _ hy ->
            if prio_lt hy y hx x
                let c = cut x t
                node c.lo x c.hi hx
            else if le x y
                if le y x then t else node (ins x hx l) y r hy
            else
                node l y (ins x hx r) hy
        _                 -> node Leaf x Leaf hx

# A node counts its subtrees' elements and its own.
lemma count_node l x r h : l~Node a, x~a, r~Node a, h~Nat
    ensures count (node l x r h) == count l + count r + 1

# `ins` at a branch whose priority is below `x`'s: the branch cut at `x`,
# under `x`.
lemma ins_cut x hx l y r n hy : Ord a, Hash a, x~a, hx~Nat, l~Node a, y~a, r~Node a, n~Nat, hy~Nat
    ensures if prio_lt hy y hx x
        ins x hx (Branch l y r n hy) == node (cut x (Branch l y r n hy)).lo x (cut x (Branch l y r n hy)).hi hx
    else
        True

# `ins` at a branch, of an element before the branch's: into the left.
lemma ins_left x hx l y r n hy : Ord a, Hash a, x~a, hx~Nat, l~Node a, y~a, r~Node a, n~Nat, hy~Nat
    ensures if not (prio_lt hy y hx x) and le x y and not (le y x)
        ins x hx (Branch l y r n hy) == node (ins x hx l) y r hy
    else
        True

# `ins` at a branch, of an element after the branch's: into the right.
lemma ins_right x hx l y r n hy : Ord a, Hash a, x~a, hx~Nat, l~Node a, y~a, r~Node a, n~Nat, hy~Nat
    ensures if not (prio_lt hy y hx x) and not (le x y)
        ins x hx (Branch l y r n hy) == node l y (ins x hx r) hy
    else
        True

# Putting an element in gives a treap that has it.
lemma ins_ok x t lo hi top : Ord a, Hash a, x~a, t~Node a, lo~Option a, hi~Option a, top~Option a,
                             ok t lo hi top, after lo x, before x hi, under x top
    ensures ok (ins x (hash x) t) lo hi top and has x (ins x (hash x) t)
    proof
        match t
            Branch l y r n hy ->
                have refl y
                have total x y
                if below y x
                    have retop t lo hi top (Some x)
                    have split_ok x t lo hi (Some x)
                    have ins_cut x (hash x) l y r n hy
                    have node_ok (cut x t).lo x (cut x t).hi lo hi top
                else if le x y and le y x
                    have antisym x y
                else if le x y
                    have below_total x y
                    have ins_ok x l lo (Some y) (Some y)
                    have ins_left x (hash x) l y r n hy
                    have node_ok (ins x (hash x) l) y r lo hi top
                else
                    have below_total x y
                    have ins_ok x r (Some y) hi (Some y)
                    have ins_right x (hash x) l y r n hy
                    have node_ok l y (ins x (hash x) r) lo hi top
            _                 -> auto

# Putting in an element that is there changes nothing.
lemma ins_same x t lo hi top : Ord a, Hash a, x~a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top, has x t
    ensures ins x (hash x) t == t
    proof
        match t
            Branch l y r n hy ->
                have refl y
                have total x y
                have lt_asym x y
                have bound_if x l lo (Some y) (Some y)
                have bound_if x r (Some y) hi (Some y)
                have below_asym x y
                if le x y and le y x
                    auto
                else if le x y
                    have ins_same x l lo (Some y) (Some y)
                    have ins_left x (hash x) l y r n hy
                    have node_same t lo hi top
                else
                    have ins_same x r (Some y) hi (Some y)
                    have ins_right x (hash x) l y r n hy
                    have node_same t lo hi top
            _                 -> auto

# Putting an element in adds that element.
lemma ins_has w x t lo hi top : Ord a, Hash a, w~a, x~a, t~Node a, lo~Option a, hi~Option a, top~Option a,
                                ok t lo hi top
    ensures has w (ins x (hash x) t) == (w == x or has w t)
    proof
        match t
            Branch l y r _ hy ->
                if below y x
                    have split_has w x t lo hi top
                    have lt_asym w x
                    have total w x
                    have refl x
                    if le w x and le x w
                        have antisym w x
                    else
                        auto
                else if le x y and le y x
                    have antisym x y
                    have ins_same x t lo hi top
                else if le x y
                    have ins_has w x l lo (Some y) (Some y)
                else
                    have ins_has w x r (Some y) hi (Some y)
            _                 -> auto

# Putting a new element in adds one.
lemma ins_count x t lo hi top : Ord a, Hash a, x~a, t~Node a, lo~Option a, hi~Option a, top~Option a,
                                ok t lo hi top, not (has x t), after lo x, before x hi
    ensures count (ins x (hash x) t) == count t + 1
    proof
        match t
            Branch l y r n hy ->
                have ok_bare t lo hi top
                if below y x
                    have retop t lo hi top (Some x)
                    have split_ok x t lo hi (Some x)
                    have split_count x t
                    have not (cut x t).found
                    have ins_cut x (hash x) l y r n hy
                    have count_node (cut x t).lo x (cut x t).hi (hash x)
                else if le x y and le y x
                    have antisym x y
                else if le x y
                    have ins_count x l lo (Some y) (Some y)
                else
                    have total x y
                    have ins_count x r (Some y) hi (Some y)
            _                 -> auto

# `t` without `x`: `x`'s subtrees joined in its place.
fn del x t -> u : Ord a, Hash a, x~a, t~Node a, u~Node a
    match t
        Branch l y r _ hy ->
            if le x y
                if le y x then join l r else node (del x l) y r hy
            else
                node l y (del x r) hy
        _                 -> t

# Taking an element out gives a treap.
lemma del_ok x t lo hi top : Ord a, Hash a, x~a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top
    ensures ok (del x t) lo hi top
    proof
        match t
            Branch l y r _ hy ->
                if le x y and le y x
                    have join_ok l r y lo hi (Some y)
                    have raise (join l r) lo hi y top
                else if le x y
                    have del_ok x l lo (Some y) (Some y)
                else
                    have del_ok x r (Some y) hi (Some y)
            _                 -> auto

# Taking an element out removes that element.
lemma del_has w x t lo hi top : Ord a, Hash a, w~a, x~a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top
    ensures has w (del x t) == (has w t and w != x)
    proof
        match t
            Branch l y r _ hy ->
                have refl y
                have lt_asym w y
                have lt_asym x y
                have bound_if w l lo (Some y) (Some y)
                have bound_if w r (Some y) hi (Some y)
                if le x y and le y x
                    have antisym x y
                    have ok_bare l lo (Some y) (Some y)
                    have ok_bare r (Some y) hi (Some y)
                    have join_has w l r
                else if le x y
                    have del_has w x l lo (Some y) (Some y)
                    have del x t == node (del x l) y r hy
                    have has_node w (del x l) y r hy
                else
                    have total x y
                    have del_has w x r (Some y) hi (Some y)
                    have del x t == node l y (del x r) hy
                    have has_node w l y (del x r) hy
            _                 -> auto

# Taking an element out takes one off the count where it was there.
lemma del_count x t lo hi top : Ord a, Hash a, x~a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top
    ensures count (del x t) + bit (has x t) == count t
    proof
        match t
            Branch l y r _ hy ->
                have refl y
                have lt_asym x y
                have bound_if x l lo (Some y) (Some y)
                have bound_if x r (Some y) hi (Some y)
                if le x y and le y x
                    have antisym x y
                    have ok_bare l lo (Some y) (Some y)
                    have ok_bare r (Some y) hi (Some y)
                    have join_has x l r
                else if le x y
                    have del_count x l lo (Some y) (Some y)
                    have del x t == node (del x l) y r hy
                else
                    have total x y
                    have del_count x r (Some y) hi (Some y)
                    have del x t == node l y (del x r) hy
            _                 -> auto

# Taking out an element that isn't there changes nothing.
lemma del_absent x t lo hi top : Ord a, Hash a, x~a, t~Node a, lo~Option a, hi~Option a, top~Option a, ok t lo hi top
    ensures not (has x t) implies del x t == t
    proof
        match t
            Branch l y r _ hy ->
                if le x y and le y x
                    have antisym x y
                else if le x y
                    have del_absent x l lo (Some y) (Some y)
                else
                    have del_absent x r (Some y) hi (Some y)
            _                 -> auto

# The treap of `t`'s elements from `lo` up to `hi`, `hi` not included:
# `t` cut at `lo` and the part after it cut at `hi`, with `lo` put back in
# where `t` has it.
fn range_tree lo hi t -> u : Ord a, Hash a, lo~a, hi~a, t~Node a, ok t None None None, u~Node a, ok u None None None
    let a = cut lo t
    have split_ok lo t None None None
    have widen_lo a.hi lo None None None
    let b = cut hi a.hi
    have split_ok hi a.hi None None None
    have widen_hi b.lo hi None None None
    have ins_ok lo b.lo None None None
    if a.found and lo < hi then ins lo (hash lo) b.lo else b.lo

# `range_tree lo hi t` has the elements of `t` from `lo` up to `hi`.
lemma range_has x lo hi t : Ord a, Hash a, x~a, lo~a, hi~a, t~Node a, ok t None None None, lo <= hi
    ensures has x (range_tree lo hi t) == (lo <= x and x < hi and has x t)
    proof
        have cmp x lo
        have cmp x hi
        have cmp lo hi
        let a = cut lo t
        have split_ok lo t None None None
        have split_has x lo t None None None
        have widen_lo a.hi lo None None None
        let b = cut hi a.hi
        have split_ok hi a.hi None None None
        have split_has x hi a.hi None None None
        have widen_hi b.lo hi None None None
        have find_has lo t None None None
        if a.found and lo < hi
            have range_tree lo hi t == ins lo (hash lo) b.lo
            have ins_has x lo b.lo None None None
            if x == lo
                auto
            else
                auto
        else
            have range_tree lo hi t == b.lo

# `t` cut after its first `n` elements, by the sizes its nodes record.
fn rank n t -> c : n~Nat, t~Node a, c~Cut a
    match t
        Branch l x r _ hx ->
            if n <= weight l
                let c = rank n l
                Cut c.lo False (node c.hi x r hx)
            else
                let c = rank (n - weight l - 1) r
                Cut (node l x c.lo hx) False c.hi
        _                 -> Cut Leaf False Leaf

# Cut by rank, a treap gives two treaps within its bounds, of the first `n`
# elements and the others.
lemma rank_ok n t lo hi top : Ord a, Hash a, n~Nat, t~Node a, lo~Option a, hi~Option a, top~Option a,
                              ok t lo hi top, n <= weight t
    ensures ok (rank n t).lo lo hi top and ok (rank n t).hi lo hi top and weight (rank n t).lo == n and
            weight (rank n t).lo + weight (rank n t).hi == weight t
    proof
        match t
            Branch l x r _ hx ->
                have ok_bare t lo hi top
                if n <= weight l
                    let c = rank n l
                    have rank n t == Cut c.lo False (node c.hi x r hx)
                    have rank_ok n l lo (Some x) (Some x)
                    have widen_hi c.lo x lo hi (Some x)
                    have raise c.lo lo hi x top
                    have node_ok c.hi x r lo hi top
                else
                    let c = rank (n - weight l - 1) r
                    have rank n t == Cut (node l x c.lo hx) False c.hi
                    have rank_ok (n - weight l - 1) r (Some x) hi (Some x)
                    have widen_lo c.hi x lo hi (Some x)
                    have raise c.hi lo hi x top
                    have node_ok l x c.lo lo hi top
            _                 -> auto

# Cut by rank, neither piece is larger than the tree.
lemma rank_size n t : n~Nat, t~Node a
    ensures size (rank n t).lo <= size t and size (rank n t).hi <= size t
    proof
        match t
            Branch l x r _ hx ->
                if n <= weight l
                    have rank_size n l
                else
                    have rank_size (n - weight l - 1) r
            _                 -> auto

# A spine put onto a path is no larger than another, when the tree and
# the path together are no larger: `size` counts their nodes, which the
# spine keeps but for the leaf at its bottom.
lemma spine_le w t z u y : w~a, t~Node a, z~Node a, u~Node a, y~Node a, bare t, bare u,
                           size (Step w t z 0) <= size (Step w u y 0)
    ensures size (spine t z) <= size (spine u y)
    proof
        decreasing (size t, size u)
        match t
            Branch l x r _ hx -> have spine_le w l (Step x r z hx) u y
            _                 ->
                match u
                    Branch l x r _ hx -> have spine_le w t z l (Step x r y hx)
                    _                 -> auto

# ── Unique representation ─────────────────────────────────────────────────────

# Trees with the same root and the same elements have subtrees with the
# same elements.
lemma same_parts l1 x r1 l2 r2 lo hi top : Ord a, Hash a, l1~Node a, x~a, r1~Node a, l2~Node a, r2~Node a,
                                           lo~Option a, hi~Option a, top~Option a,
                                           ok (node l1 x r1 (hash x)) lo hi top, ok (node l2 x r2 (hash x)) lo hi top,
                                           same: forall w : w~a, has w (node l1 x r1 (hash x)) == has w (node l2 x r2 (hash x))
    ensures forall w : w~a, has w l1 == has w l2 and has w r1 == has w r2
    proof
        have same w
        have bound_if w l1 lo (Some x) (Some x)
        have bound_if w r1 (Some x) hi (Some x)
        have bound_if w l2 lo (Some x) (Some x)
        have bound_if w r2 (Some x) hi (Some x)
        have lt_asym w x

# Treaps with the same elements are equal: the root is the element of
# highest priority, and so on down (unique representation).
lemma unique t1 t2 lo hi top : Ord a, Hash a, t1~Node a, t2~Node a, lo~Option a, hi~Option a, top~Option a,
                               ok t1 lo hi top, ok t2 lo hi top,
                               same: forall w : w~a, has w t1 == has w t2
    ensures t1 == t2
    proof
        match t1
            Branch l1 x1 r1 _ hx1 ->
                have same x1
                match t2
                    Branch l2 x2 r2 _ hx2 ->
                        have same x2
                        have bound_if x1 l2 lo (Some x2) (Some x2)
                        have bound_if x1 r2 (Some x2) hi (Some x2)
                        have bound_if x2 l1 lo (Some x1) (Some x1)
                        have bound_if x2 r1 (Some x1) hi (Some x1)
                        have below_asym x1 x2
                        have same_parts l1 x1 r1 l2 r2 lo hi top
                        have unique l1 l2 lo (Some x1) (Some x1)
                        have unique r1 r2 (Some x1) hi (Some x1)
                    _                     -> auto
            _                     ->
                match t2
                    Branch _ x2 _ _ hx2 -> have same x2
                    _                   -> auto

# Sets with the same members have trees with the same elements.
lemma same_trees s t : Ord a, Hash a, s~Set a, t~Set a, same: forall w : w~a, member w s == member w t
    ensures forall w : w~a, has w (root s) == has w (root t)
    proof
        have same w
        have member_has w s
        have member_has w t

# ── Sets and their trees ──────────────────────────────────────────────────────

# The treap a set's path stands for, in time proportional to the path's
# length.
fn root s -> t : Ord a, Hash a, s~Set a, t~Node a
    match s
        Set _ z -> tree z

# A set's tree is a treap of as many elements as it counts.
lemma root_ok s : Ord a, Hash a, s~Set a
    ensures ok (root s) None None None and count (root s) == Seq.len s
    proof
        match s
            Set n z -> have count_close z Leaf

# The set of a treap's elements, in time proportional to its left spine.
fn make t -> s : Ord a, Hash a, t~Node a, ok t None None None, s~Set a, root s == t, Seq.len s == count t
    have ok_bare t None None None
    have weight_count t
    have close_spine t Leaf
    have spine_path t Leaf
    Set (weight t) (spine t Leaf)

# Membership is that of the set's tree.
lemma member_has x s : Ord a, Hash a, x~a, s~Set a
    ensures member x s == has x (root s)
    proof
        match s
            Set _ z ->
                have seek_has x z Leaf
                have has_close x z Leaf

# The parts of a set's tree cut at `v` are treaps, and `split v s` is made
# of them.
lemma split_cut v s : Ord a, Hash a, v~a, s~Set a
    ensures ok (cut v (root s)).lo None None None and ok (cut v (root s)).hi None None None and
            split v s == (make (cut v (root s)).lo, (cut v (root s)).found, make (cut v (root s)).hi)
    proof
        have root_ok s
        let c = cut v (root s)
        have split_ok v (root s) None None None
        have widen_hi c.lo v None None None
        have widen_lo c.hi v None None None

# The sets `split v s` gives have the elements of the parts of `s`'s tree
# cut at `v`. Stated apart from what those parts hold, so that the proof of
# `member_split` has no `make` in it: each `make` brings its postconditions
# and its result's invariants into a proof, and with them Z3 searches much
# longer, even for a goal the other facts give at once.
lemma split_member x v s : Ord a, Hash a, x~a, v~a, s~Set a
    ensures match split v s
        (lo, _, hi) -> member x lo == has x (cut v (root s)).lo and member x hi == has x (cut v (root s)).hi
    proof
        have split_cut v s
        have member_has x (make (cut v (root s)).lo)
        have member_has x (make (cut v (root s)).hi)

# The parts of a set's tree cut at `v` have the elements of the set before
# `v`, and those after it.
lemma cut_has x v s : Ord a, Hash a, x~a, v~a, s~Set a
    ensures has x (cut v (root s)).lo == (member x s and lt x v) and has x (cut v (root s)).hi == (member x s and lt v x)
    proof
        have root_ok s
        have split_has x v (root s) None None None
        have member_has x s

# `split v s` finds `v` exactly where it is an element of `s`.
lemma split_found v s : Ord a, Hash a, v~a, s~Set a
    ensures match split v s
        (_, found, _) -> found == member v s
    proof
        have root_ok s
        have split_ok v (root s) None None None
        have member_has v s

# The set of a treap no larger than a set's tree is no larger than the set.
lemma make_size t s : Ord a, Hash a, t~Node a, s~Set a, ok t None None None, count t <= Seq.len s,
                      size (spine t Leaf) <= size (spine (root s) Leaf)
    ensures size (make t) <= size s
    proof
        have ok_bare t None None None
        have weight_count t
        match s
            Set n z -> auto

# Inserting into a set puts the element into its tree.
lemma insert_root y s : Ord a, Hash a, y~a, s~Set a
    ensures root (insert y s) == ins y (hash y) (root s)
    proof
        have root_ok s
        have find_has y (root s) None None None
        have ins_ok y (root s) None None None
        have member_has y s
        if member y s
            have ins_same y (root s) None None None
            have insert y s == s
        else
            have ins_count y (root s) None None None
            have insert y s == make (ins y (hash y) (root s))

# Removing from a set takes the element out of its tree.
lemma remove_root y s : Ord a, Hash a, y~a, s~Set a
    ensures root (remove y s) == del y (root s)
    proof
        have root_ok s
        have find_has y (root s) None None None
        have del_absent y (root s) None None None
        have member_has y s
        if member y s
            have del_ok y (root s) None None None
            have del_count y (root s) None None None
            have remove y s == make (del y (root s))
        else
            have remove y s == s

# `uncons` gives the smallest element and the set of the others.
lemma uncons_member w s : Ord a, Hash a, w~a, s~Set a
    ensures match Seq.uncons s
        None           -> not (member w s)
        Some (x, rest) -> member w s == (w == x or member w rest) and (member w rest implies lt x w)
    proof
        have member_has w s
        match s
            Set n z ->
                match z
                    Step x r up hx ->
                        have rest_canonical n x r up hx
                        let rest = Set (n - 1) (spine r up)
                        have Seq.uncons s == Some (x, rest)
                        have member_has w rest
                        have close_spine r up
                        have has_close w up (node Leaf x r hx)
                        have has_close w up r
                        have close_focus up (node Leaf x r hx)
                        have bound_if w r (Some x) (first up) (Some x)
                        if has w up
                            have path_after w x up (node Leaf x r hx)
                        else
                            auto
                    _              -> auto

# ── Union, intersection, difference ───────────────────────────────────────────

# The treap of the elements of both: the root of higher priority, with
# the other tree cut at it and each side united.
fn tree_union t1 t2 -> m : Ord a, Hash a, t1~Node a, t2~Node a, m~Node a
    decreasing count t1 + count t2
    match t1
        Branch l1 x r1 _ hx ->
            match t2
                Branch l2 y r2 _ hy ->
                    if prio_lt hy y hx x
                        let c = cut x t2
                        have split_le x t2
                        let u = tree_union l1 c.lo
                        let v = tree_union r1 c.hi
                        node u x v hx
                    else
                        let c = cut y t1
                        have split_le y t1
                        let u = tree_union c.lo l2
                        let v = tree_union c.hi r2
                        node u y v hy
                _                   -> t1
        _                   -> t2

# A union of treaps is a treap.
lemma union_ok t1 t2 lo hi top : Ord a, Hash a, t1~Node a, t2~Node a, lo~Option a, hi~Option a, top~Option a,
                                 ok t1 lo hi top, ok t2 lo hi top
    ensures ok (tree_union t1 t2) lo hi top
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x r1 _ hx ->
                match t2
                    Branch l2 y r2 _ hy ->
                        have ok_bare t1 lo hi top
                        have ok_bare t2 lo hi top
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            have union_ok l1 c.lo lo (Some x) (Some x)
                            have union_ok r1 c.hi (Some x) hi (Some x)
                            have tree_union t1 t2 == node (tree_union l1 c.lo) x (tree_union r1 c.hi) hx
                            have node_ok (tree_union l1 c.lo) x (tree_union r1 c.hi) lo hi top
                        else
                            let c = cut y t1
                            have split_le y t1
                            if x == y
                                have union_ok c.lo l2 lo (Some y) (Some y)
                                have union_ok c.hi r2 (Some y) hi (Some y)
                                have tree_union t1 t2 == node (tree_union c.lo l2) y (tree_union c.hi r2) hy
                                have node_ok (tree_union c.lo l2) y (tree_union c.hi r2) lo hi top
                            else
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have union_ok c.lo l2 lo (Some y) (Some y)
                                have union_ok c.hi r2 (Some y) hi (Some y)
                                have tree_union t1 t2 == node (tree_union c.lo l2) y (tree_union c.hi r2) hy
                                have node_ok (tree_union c.lo l2) y (tree_union c.hi r2) lo hi top
                    _                   -> auto
            _                   -> auto

# A union holds the elements of either.
lemma union_has w t1 t2 lo hi top : Ord a, Hash a, w~a, t1~Node a, t2~Node a, lo~Option a, hi~Option a, top~Option a,
                                    ok t1 lo hi top, ok t2 lo hi top
    ensures has w (tree_union t1 t2) == (has w t1 or has w t2)
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x r1 _ hx ->
                match t2
                    Branch l2 y r2 _ hy ->
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            have split_has w x t2 lo hi (Some x)
                            let u = tree_union l1 c.lo
                            let v = tree_union r1 c.hi
                            have union_has w l1 c.lo lo (Some x) (Some x)
                            have union_has w r1 c.hi (Some x) hi (Some x)
                            have tree_union t1 t2 == node u x v hx
                            have has_node w u x v hx
                            have cmp w x
                        else
                            have split_le y t1
                            have bound_if w l2 lo (Some y) (Some y)
                            have bound_if w r2 (Some y) hi (Some y)
                            have lt_asym w y
                            have cmp w y
                            if x == y
                                have cut y t1 == Cut l1 True r1
                                let u = tree_union l1 l2
                                let v = tree_union r1 r2
                                have union_has w l1 l2 lo (Some y) (Some y)
                                have union_has w r1 r2 (Some y) hi (Some y)
                                have tree_union t1 t2 == node u y v hy
                                have has_node w u y v hy
                                have bound_if w l1 lo (Some y) (Some y)
                                have bound_if w r1 (Some y) hi (Some y)
                            else
                                let c = cut y t1
                                have split_has w y t1 lo hi top
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                let u = tree_union c.lo l2
                                let v = tree_union c.hi r2
                                have union_has w c.lo l2 lo (Some y) (Some y)
                                have union_has w c.hi r2 (Some y) hi (Some y)
                                have tree_union t1 t2 == node u y v hy
                                have has_node w u y v hy
                    _                   -> auto
            _                   -> auto

# The treap of the elements of both: as `tree_union`, keeping the root
# only where the other tree has it.
fn tree_inter t1 t2 -> m : Ord a, Hash a, t1~Node a, t2~Node a, m~Node a
    decreasing count t1 + count t2
    match t1
        Branch l1 x r1 _ hx ->
            match t2
                Branch l2 y r2 _ hy ->
                    if prio_lt hy y hx x
                        let c = cut x t2
                        have split_le x t2
                        let u = tree_inter l1 c.lo
                        let v = tree_inter r1 c.hi
                        if c.found
                            node u x v hx
                        else
                            join u v
                    else
                        let c = cut y t1
                        have split_le y t1
                        let u = tree_inter c.lo l2
                        let v = tree_inter c.hi r2
                        if c.found
                            node u y v hy
                        else
                            join u v
                _                   -> Leaf
        _                   -> Leaf

# An intersection of treaps is a treap.
lemma inter_ok t1 t2 lo hi top : Ord a, Hash a, t1~Node a, t2~Node a, lo~Option a, hi~Option a, top~Option a,
                                 ok t1 lo hi top, ok t2 lo hi top
    ensures ok (tree_inter t1 t2) lo hi top
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x r1 _ hx ->
                match t2
                    Branch l2 y r2 _ hy ->
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            let u = tree_inter l1 c.lo
                            let v = tree_inter r1 c.hi
                            have inter_ok l1 c.lo lo (Some x) (Some x)
                            have inter_ok r1 c.hi (Some x) hi (Some x)
                            if c.found
                                have tree_inter t1 t2 == node u x v hx
                                have node_ok u x v lo hi top
                            else
                                have tree_inter t1 t2 == join u v
                                have join_ok u v x lo hi (Some x)
                                have raise (join u v) lo hi x top
                        else
                            let c = cut y t1
                            have split_le y t1
                            let u = tree_inter c.lo l2
                            let v = tree_inter c.hi r2
                            have cmp x y
                            if x == y
                                have inter_ok c.lo l2 lo (Some y) (Some y)
                                have inter_ok c.hi r2 (Some y) hi (Some y)
                                have tree_inter t1 t2 == node u y v hy
                                have node_ok u y v lo hi top
                            else
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have inter_ok c.lo l2 lo (Some y) (Some y)
                                have inter_ok c.hi r2 (Some y) hi (Some y)
                                have tree_inter t1 t2 == (if c.found then node u y v hy else join u v)
                                if c.found
                                    have node_ok u y v lo hi top
                                else
                                    have join_ok u v y lo hi (Some y)
                                    have raise (join u v) lo hi y top
                    _                   -> auto
            _                   -> auto

# An intersection holds the elements of both.
lemma inter_has w t1 t2 lo hi top : Ord a, Hash a, w~a, t1~Node a, t2~Node a, lo~Option a, hi~Option a, top~Option a,
                                    ok t1 lo hi top, ok t2 lo hi top
    ensures has w (tree_inter t1 t2) == (has w t1 and has w t2)
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x r1 _ hx ->
                match t2
                    Branch l2 y r2 _ hy ->
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            have split_has w x t2 lo hi (Some x)
                            let u = tree_inter l1 c.lo
                            let v = tree_inter r1 c.hi
                            have inter_has w l1 c.lo lo (Some x) (Some x)
                            have inter_has w r1 c.hi (Some x) hi (Some x)
                            have bound_if w l1 lo (Some x) (Some x)
                            have bound_if w r1 (Some x) hi (Some x)
                            have lt_asym w x
                            have cmp w x
                            if c.found
                                have tree_inter t1 t2 == node u x v hx
                                have has_node w u x v hx
                                if w == x
                                    auto
                                else
                                    auto
                            else
                                have tree_inter t1 t2 == join u v
                                have inter_ok l1 c.lo lo (Some x) (Some x)
                                have inter_ok r1 c.hi (Some x) hi (Some x)
                                have ok_bare u lo (Some x) (Some x)
                                have ok_bare v (Some x) hi (Some x)
                                have join_has w u v
                                if w == x
                                    auto
                                else
                                    auto
                        else
                            have split_le y t1
                            have bound_if w l2 lo (Some y) (Some y)
                            have bound_if w r2 (Some y) hi (Some y)
                            have lt_asym w y
                            have cmp w y
                            have cmp x y
                            if x == y
                                have cut y t1 == Cut l1 True r1
                                let u = tree_inter l1 l2
                                let v = tree_inter r1 r2
                                have tree_inter t1 t2 == node u y v hy
                                have inter_has w l1 l2 lo (Some y) (Some y)
                                have inter_has w r1 r2 (Some y) hi (Some y)
                                have bound_if w l1 lo (Some y) (Some y)
                                have bound_if w r1 (Some y) hi (Some y)
                                have has_node w u y v hy
                            else
                                let c = cut y t1
                                have split_has w y t1 lo hi top
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have bound_if y t1 lo hi (Some y)
                                have below_asym y y
                                let u = tree_inter c.lo l2
                                let v = tree_inter c.hi r2
                                have tree_inter t1 t2 == join u v
                                have inter_ok c.lo l2 lo (Some y) (Some y)
                                have inter_ok c.hi r2 (Some y) hi (Some y)
                                have inter_has w c.lo l2 lo (Some y) (Some y)
                                have inter_has w c.hi r2 (Some y) hi (Some y)
                                have ok_bare u lo (Some y) (Some y)
                                have ok_bare v (Some y) hi (Some y)
                                have join_has w u v
                                if w == y
                                    auto
                                else
                                    auto
                    _                   -> auto
            _                   -> auto

# The treap of the elements of `t1` not in `t2`, the same way.
fn tree_diff t1 t2 -> m : Ord a, Hash a, t1~Node a, t2~Node a, m~Node a
    decreasing count t1 + count t2
    match t1
        Branch l1 x r1 _ hx ->
            match t2
                Branch l2 y r2 _ hy ->
                    if prio_lt hy y hx x
                        let c = cut x t2
                        have split_le x t2
                        let u = tree_diff l1 c.lo
                        let v = tree_diff r1 c.hi
                        if c.found
                            join u v
                        else
                            node u x v hx
                    else
                        let c = cut y t1
                        have split_le y t1
                        let u = tree_diff c.lo l2
                        let v = tree_diff c.hi r2
                        join u v
                _                   -> t1
        _                   -> Leaf

# A difference of treaps is a treap.
lemma diff_ok t1 t2 lo hi top : Ord a, Hash a, t1~Node a, t2~Node a, lo~Option a, hi~Option a, top~Option a,
                                ok t1 lo hi top, ok t2 lo hi top
    ensures ok (tree_diff t1 t2) lo hi top
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x r1 _ hx ->
                match t2
                    Branch l2 y r2 _ hy ->
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            let u = tree_diff l1 c.lo
                            let v = tree_diff r1 c.hi
                            have diff_ok l1 c.lo lo (Some x) (Some x)
                            have diff_ok r1 c.hi (Some x) hi (Some x)
                            if c.found
                                have tree_diff t1 t2 == join u v
                                have join_ok u v x lo hi (Some x)
                                have raise (join u v) lo hi x top
                            else
                                have tree_diff t1 t2 == node u x v hx
                                have node_ok u x v lo hi top
                        else
                            let c = cut y t1
                            have split_le y t1
                            have ok_bare t1 lo hi top
                            have split_count y t1
                            let u = tree_diff c.lo l2
                            let v = tree_diff c.hi r2
                            have tree_diff t1 t2 == join u v
                            have cmp x y
                            if x == y
                                have diff_ok c.lo l2 lo (Some y) (Some y)
                                have diff_ok c.hi r2 (Some y) hi (Some y)
                                have ok_bare u lo (Some y) (Some y)
                                have ok_bare v (Some y) hi (Some y)
                                have join_has y u v
                                have join_ok u v y lo hi (Some y)
                                have raise (join u v) lo hi y top
                            else
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have diff_ok c.lo l2 lo (Some y) (Some y)
                                have diff_ok c.hi r2 (Some y) hi (Some y)
                                have ok_bare u lo (Some y) (Some y)
                                have ok_bare v (Some y) hi (Some y)
                                have join_has y u v
                                have join_ok u v y lo hi (Some y)
                                have raise (join u v) lo hi y top
                    _                   -> auto
            _                   -> auto

# A difference holds the elements of the first not in the second.
lemma diff_has w t1 t2 lo hi top : Ord a, Hash a, w~a, t1~Node a, t2~Node a, lo~Option a, hi~Option a, top~Option a,
                                   ok t1 lo hi top, ok t2 lo hi top
    ensures has w (tree_diff t1 t2) == (has w t1 and not (has w t2))
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x r1 _ hx ->
                match t2
                    Branch l2 y r2 _ hy ->
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            have split_has w x t2 lo hi (Some x)
                            let u = tree_diff l1 c.lo
                            let v = tree_diff r1 c.hi
                            have diff_has w l1 c.lo lo (Some x) (Some x)
                            have diff_has w r1 c.hi (Some x) hi (Some x)
                            have bound_if w l1 lo (Some x) (Some x)
                            have bound_if w r1 (Some x) hi (Some x)
                            have lt_asym w x
                            have cmp w x
                            if c.found
                                have tree_diff t1 t2 == join u v
                                have diff_ok l1 c.lo lo (Some x) (Some x)
                                have diff_ok r1 c.hi (Some x) hi (Some x)
                                have ok_bare u lo (Some x) (Some x)
                                have ok_bare v (Some x) hi (Some x)
                                have join_has w u v
                                if lt w x
                                    auto
                                else if lt x w
                                    auto
                                else
                                    auto
                            else
                                have tree_diff t1 t2 == node u x v hx
                                have has_node w u x v hx
                                if w == x
                                    auto
                                else
                                    auto
                        else
                            have split_le y t1
                            have bound_if w l2 lo (Some y) (Some y)
                            have bound_if w r2 (Some y) hi (Some y)
                            have lt_asym w y
                            have cmp w y
                            have cmp x y
                            if x == y
                                have cut y t1 == Cut l1 True r1
                                let u = tree_diff l1 l2
                                let v = tree_diff r1 r2
                                have tree_diff t1 t2 == join u v
                                have diff_ok l1 l2 lo (Some y) (Some y)
                                have diff_ok r1 r2 (Some y) hi (Some y)
                                have diff_has w l1 l2 lo (Some y) (Some y)
                                have diff_has w r1 r2 (Some y) hi (Some y)
                                have bound_if w l1 lo (Some y) (Some y)
                                have bound_if w r1 (Some y) hi (Some y)
                                have ok_bare u lo (Some y) (Some y)
                                have ok_bare v (Some y) hi (Some y)
                                have join_has w u v
                            else
                                let c = cut y t1
                                have split_has w y t1 lo hi top
                                let u = tree_diff c.lo l2
                                let v = tree_diff c.hi r2
                                have tree_diff t1 t2 == join u v
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have diff_ok c.lo l2 lo (Some y) (Some y)
                                have diff_ok c.hi r2 (Some y) hi (Some y)
                                have diff_has w c.lo l2 lo (Some y) (Some y)
                                have diff_has w c.hi r2 (Some y) hi (Some y)
                                have ok_bare u lo (Some y) (Some y)
                                have ok_bare v (Some y) hi (Some y)
                                have join_has w u v
                                if lt w y
                                    auto
                                else if lt y w
                                    auto
                                else
                                    auto
                    _                   -> auto
            _                   -> auto

# ── Order of elements ─────────────────────────────────────────────────────────

# The largest element of a path's tree: up to the root, then right.
fn peak z -> r : z~Node a, r~Option a
    match z
        Step x r up hx ->
            match up
                Step _ _ _ _ -> peak up
                _            -> Some (rightmost x r)
        _              -> None

# The largest element of a path's tree is in the path, and every element
# of the tree is before or with it.
lemma peak_has w z t : Ord a, Hash a, w~a, z~Node a, t~Node a, path z, ok (close z t) None None None
    ensures match peak z
        Some m -> has m z and (has w (close z t) implies le w m)
        None   -> first z == None
    proof
        match z
            Step x r up hx   ->
                have close_focus up (node t x r hx)
                match up
                    Step _ _ _ _ -> have peak_has w up (node t x r hx)
                    _            ->
                        have close_focus z t
                        have rightmost_max w x r (Some x) (Some x)
                        have rightmost_max x x r (Some x) (Some x)
                        have bound_if w t None (Some x) (Some x)
                        have cmp w x
                        have le_trans_if w x (rightmost x r)
            Leaf             -> auto
            Branch _ _ _ _ _ -> auto

# `rightmost x t` is `x` or in `t`, and `x` and the elements of `t` are before
# or with it, for `t` a treap after `x`.
lemma rightmost_max w x t lo top : Ord a, Hash a, w~a, x~a, t~Node a, lo~Option a, top~Option a, ok t (Some x) None top
    ensures (rightmost x t == x or has (rightmost x t) t) and ((w == x or has w t) implies le w (rightmost x t))
    proof
        match t
            Branch l y r _ hy ->
                have rightmost_max w y r (Some y) (Some y)
                have rightmost_max y y r (Some y) (Some y)
                have bound_if w l (Some x) (Some y) (Some y)
                have refl x
                have cmp w y
                have cmp x y
                have cmp w x
                have le_trans_if w y (rightmost y r)
                have le_trans_if x y (rightmost y r)
                have lt_trans_if x w y
            Leaf              -> have refl x
            Step _ _ _ _      -> auto

# The last element of `x` followed by the tree `t`.
fn rightmost x t -> r : x~a, t~Node a, r~a
    match t
        Branch _ y r _ hy -> rightmost y r
        _                 -> x

# ── Building from a list ──────────────────────────────────────────────────────

# Whether `xs` is in increasing order, each element after `lo` and after
# the one before it.
fn chain lo xs -> r : Ord a, lo~Option a, xs~List a, r~Bool
    match xs
        x :: rest -> after lo x and chain (Some x) rest
        []        -> True

# A list in increasing order after `m` is after anything `m` is after.
lemma chain_from lo m xs : Ord a, lo~Option a, m~a, xs~List a, chain (Some m) xs, after lo m
    ensures chain lo xs
    proof
        match xs
            x :: _ -> have after_trans lo m x
            []     -> auto

# A tree of the first elements of a list, and the rest of the list.
record Built a
    tree~Node a
    rest~List a

# A tree of the first `n` elements of `xs`, in increasing order: the
# halves built on either side of the middle one, joined, and the middle
# one put in. Each step takes time proportional to the trees' depth, so
# the whole takes time linear in `n`.
fn build n xs -> b : Ord a, Hash a, n~Nat, xs~List a, n <= list.length xs, b~Built a,
                     list.length b.rest + n == list.length xs
    decreasing n
    if n == 0
        Built Leaf xs
    else
        let k = n / 2
        let l = build k xs
        match l.rest
            x :: more ->
                let r = build (n - k - 1) more
                Built (ins x (hash x) (join l.tree r.tree)) r.rest
            []        -> Built Leaf []

# Built from a list in increasing order, a treap of its first elements,
# below the next one.
lemma build_ok n xs lo : Ord a, Hash a, n~Nat, xs~List a, lo~Option a, n <= list.length xs, chain lo xs
    ensures ok (build n xs).tree lo (list.head (build n xs).rest) None and chain lo (build n xs).rest
    proof
        decreasing n
        if n == 0
            auto
        else
            let k = n / 2
            let l = build k xs
            have build_ok k xs lo
            match l.rest
                x :: more ->
                    let r = build (n - k - 1) more
                    have build n xs == Built (ins x (hash x) (join l.tree r.tree)) r.rest
                    have build_ok (n - k - 1) more (Some x)
                    have chain_from lo x r.rest
                    have join_ok l.tree r.tree x lo (list.head r.rest) None
                    have ins_ok x (join l.tree r.tree) lo (list.head r.rest) None
                []        -> auto

# The first elements are in the tree, the others in the rest.
lemma build_has w n xs lo : Ord a, Hash a, w~a, n~Nat, xs~List a, lo~Option a, n <= list.length xs, chain lo xs
    ensures list.contains xs w == (has w (build n xs).tree or list.contains (build n xs).rest w)
    proof
        decreasing n
        if n == 0
            auto
        else
            let k = n / 2
            let l = build k xs
            have build_ok k xs lo
            have build_has w k xs lo
            match l.rest
                x :: more ->
                    let r = build (n - k - 1) more
                    have build n xs == Built (ins x (hash x) (join l.tree r.tree)) r.rest
                    have build_ok (n - k - 1) more (Some x)
                    have build_has w (n - k - 1) more (Some x)
                    have chain_from lo x r.rest
                    have join_ok l.tree r.tree x lo (list.head r.rest) None
                    have ok_bare l.tree lo (Some x) None
                    have ok_bare r.tree (Some x) (list.head r.rest) None
                    have join_has w l.tree r.tree
                    have ins_has w x (join l.tree r.tree) lo (list.head r.rest) None
                []        -> auto

# Built from a whole list in increasing order, a treap, and nothing left.
lemma build_all xs : Ord a, Hash a, xs~List a, chain None xs
    ensures ok (build (list.length xs) xs).tree None None None and (build (list.length xs) xs).rest == []
    proof
        have build_ok (list.length xs) xs None
        match (build (list.length xs) xs).rest
            []     -> auto
            _ :: _ -> auto

# `xs` without an element equal to the one before it.
fn dedupe xs -> ys : Ord a, xs~List a, ys~List a
    match xs
        x :: rest ->
            match rest
                y :: _ -> if le x y and le y x then dedupe rest else x :: dedupe rest
                []     -> [x]
        []        -> []

# Dropping repeats keeps the elements.
lemma dedupe_has w xs : Ord a, w~a, xs~List a
    ensures list.contains (dedupe xs) w == list.contains xs w
    proof
        match xs
            x :: rest ->
                have dedupe_has w rest
                match rest
                    y :: _ -> have cmp x y
                    []     -> auto
            []        -> auto

# `s` with the elements of `xs`.
fn insert_all xs s -> r : Ord a, Hash a, xs~List a, s~Set a, r~Set a
    match xs
        x :: rest -> insert_all rest (insert x s)
        []        -> s

# `insert_all xs s` has the elements of `xs` and of `s`.
lemma insert_all_member w xs s : Ord a, Hash a, w~a, xs~List a, s~Set a
    ensures member w (insert_all xs s) == (list.contains xs w or member w s)
    proof
        match xs
            x :: rest ->
                have insert_all_member w rest (insert x s)
                have member_insert w x s
            []        -> auto
