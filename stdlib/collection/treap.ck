# treap.ck — ordered maps, uniquely represented: what `std.collection.set` and
# `std.collection.map` are made of, internal to `std`.
# A tree is a treap: a search tree by its keys' `Ord` and a heap by
# priority, where a key `x`'s priority is `(hash x, x)`. Different keys have
# different priorities, so the keys alone decide the tree's shape, and `==`,
# which compares structure, is equality of the keys and of the values at
# each, whatever order they were put in. The tree is kept as the path from
# its smallest key up to its root, so `pop` takes amortized constant time.
# Costs are expected, for keys that don't depend on the hash (Seidel and
# Aragon, *Randomized search trees*, 1996; Blelloch and Reid-Miller, *Fast
# set operations using treaps*, 1998).
module std.collection.treap

import std.core (Bool, True, False, Eq, Nat, Option, Some, None, Ord, antisym, le, not, refl, size, the, total, trans)
import std.seq (Seq)
import std.collection.list (List)
import std.hash (Hash, hash)
import std.collection.list

# Keys of type `k` in their order, each with a value of type `v`. Built
# only by this module's functions, so it is always the path from the
# smallest key of a treap of its keys, with their count.
internal abstract enum Tree k +v : Ord k, Hash k
    Tree n z : n~Nat, z~Node k v, canonical n z

# Two trees compare with `==` node by node.
instance Eq (Tree k v) : Eq k, Eq v

# ── Trees ─────────────────────────────────────────────────────────────────────

# The tree with no keys.
internal fn empty -> t : Ord k, Hash k, t~Tree k v
    make Leaf

# The tree of one key, with its value.
internal fn singleton x d -> t : Ord k, Hash k, x~k, d~v, t~Tree k v
    make (node Leaf x d Leaf (hash x))

# How many keys `t` has, as it records.
internal fn len t -> n : t~Tree k v, n~Nat
    match t
        Tree n _ -> n

# Whether `x` is a key of `t`.
internal fn has x t -> r : Ord k, Hash k, x~k, t~Tree k v, r~Bool
    match t
        Tree _ z -> seek x z

# The value at `x`, if `x` is a key of `t`.
internal fn get x t -> r : Ord k, Hash k, x~k, t~Tree k v, r~Option v
    match t
        Tree _ z -> seek_get x z

# `t` with `d` at `x`, in place of any value there.
internal fn insert x d t -> r : Ord k, Hash k, x~k, d~v, t~Tree k v, r~Tree k v
    let u = root t
    have root_ok t
    have ins_ok x d u None None None
    make (ins x d (hash x) u)

# `t` without `x`.
internal fn remove x t -> r : Ord k, Hash k, x~k, t~Tree k v, r~Tree k v
    if has x t
        let u = root t
        have root_ok t
        have del_ok x u None None None
        make (del x u)
    else
        t

# The smallest key and its value, if there is one.
internal fn first t -> r : t~Tree k v, r~Option (k, v)
    match t
        Tree _ z -> lowest z

# The largest key and its value, if there is one.
internal fn last t -> r : t~Tree k v, r~Option (k, v)
    match t
        Tree _ z -> peak z

# The smallest key, its value and the tree of the others: the step at the
# bottom of the path, whose right subtree's left spine becomes the bottom
# of the rest.
internal fn pop t -> r : t~Tree k v, r~Option (k, v, Tree k v),
                         match r
                             None              -> len t == 0
                             Some (_, _, rest) -> size rest < size t and len rest + 1 == len t
    match t
        Tree n z ->
            match z
                Step x d r up hx ->
                    have rest_canonical n x d r up hx
                    have spine_size x d r up
                    Some (x, d, Tree (n - 1) (spine r up))
                _                ->
                    have canonical_count n z
                    None

# The first `n` keys and the others: the tree cut by rank, from the sizes
# its nodes record, in expected O(log n).
internal fn split_at n t -> r : n~Nat, t~Tree k v, n <= len t, r~(Tree k v, Tree k v),
                                match r
                                    (piece, rest) -> size rest <= size t and len rest + n == len t and len piece == n
                                                     and (n == 0 implies rest == t)
    if n == 0
        (make Leaf, t)
    else
        split_rank n t

# `split_at`, cutting one or more keys off.
fn split_rank n t -> r : n~Nat, n > 0, t~Tree k v, n <= len t, r~(Tree k v, Tree k v),
                         match r
                             (piece, rest) -> size rest <= size t and len rest + n == len t and len piece == n
    match t
        Tree m z ->
            have root_ok t
            let u = tree z
            have ok_bare u None None None
            have weight_count u
            let c = rank n u
            have rank_ok n u None None None
            have ok_bare c.lo None None None
            have ok_bare c.hi None None None
            have weight_count c.lo
            have weight_count c.hi
            have rank_fewer n u (recorded u)
            have close_spine u Leaf
            match z
                Step x d _ _ _ ->
                    have spine_fewer x d c.hi u
                    have make_size c.hi t
                    (make c.lo, make c.hi)
                _              -> (make c.lo, make c.hi)

# The tree of the pairs of `ps`, the last value given for a key kept. A
# list whose keys never decrease takes time linear in its length; any
# other, O(n log n).
internal fn from ps -> t : Ord k, Hash k, ps~List (k, v), t~Tree k v, len t <= Seq.len ps
    let ys = dedupe ps
    if chain None ys
        have build_all ys
        have build_count (Seq.len ys) ys None
        make (build (Seq.len ys) ys).tree
    else
        have len_insert_all ps empty
        insert_all ps empty

# The keys of `s` or `t`, with `f x a b` at a key `x` of both, where `s`
# has `a` and `t` has `b`.
internal fn union_with f s t -> r : Ord k, Hash k, f~(k -> v -> v -> v), s~Tree k v, t~Tree k v, r~Tree k v
    have root_ok s
    have root_ok t
    have union_ok f (root s) (root t) None None None
    make (tree_union f (root s) (root t))

# The keys of both `s` and `t`, with `f x a b` at each.
internal fn inter_with f s t -> r : Ord k, Hash k, f~(k -> v -> wv -> uv), s~Tree k v, t~Tree k wv, r~Tree k uv
    have root_ok s
    have root_ok t
    have inter_ok f (root s) (root t) None None None
    make (tree_inter f (root s) (root t))

# The keys of `s` not in `t`, with their values in `s`.
internal fn difference s t -> r : Ord k, Hash k, s~Tree k v, t~Tree k wv, r~Tree k v
    have root_ok s
    have root_ok t
    have diff_ok (root s) (root t) None None None
    make (tree_diff (root s) (root t))

# The keys of `t` before `x`, the value at `x`, and the keys after it.
internal fn split x t -> r : Ord k, Hash k, x~k, t~Tree k v, r~(Tree k v, Option v, Tree k v)
    have root_ok t
    let c = cut x (root t)
    have split_ok x (root t) None None None
    have widen_hi c.lo x None None None
    have widen_lo c.hi x None None None
    (make c.lo, c.found, make c.hi)

# The keys of `t` from `lo` up to `hi`, `lo` included and `hi` not, for
# `lo` before `hi` or equal to it.
internal fn range lo hi t -> r : Ord k, Hash k, lo~k, hi~k, t~Tree k v, lo <= hi, r~Tree k v
    have root_ok t
    make (range_tree lo hi (root t))

# The keys `x` of `t`, with their values `d`, for which `p x d` holds.
internal fn filter p t -> r : Ord k, Hash k, p~(k -> v -> Bool), t~Tree k v, r~Tree k v
    have root_ok t
    have filter_ok p (root t) None None None
    make (tree_filter p (root t))

# The keys of `t`, with `f x d` in place of each value `d`, in the same
# shape.
internal fn map_with_key f t -> r : Ord k, Hash k, f~(k -> v -> wv), t~Tree k v, r~Tree k wv
    have root_ok t
    have map_ok f (root t) None None None
    make (tree_map f (root t))

# ── What the functions do ─────────────────────────────────────────────────────

# A key is one of a tree's where it has a value.
internal lemma has_get x t : Ord k, Hash k, x~k, t~Tree k v
    ensures has x t == (get x t != None)
    proof
        match t
            Tree _ z ->
                have root_ok t
                have seek_has x z Leaf
                have seek_get_get x z Leaf
                have has_close x z Leaf
                have get_close x z Leaf
                have has_get_node x z

# The empty tree has no keys.
internal lemma get_empty x v : Ord k, Hash k, x~k, v~ghost Type
    ensures get x (the (Tree k v) empty) == None
    proof
        auto

# `singleton y d` has `d` at `y` and nothing else.
internal lemma get_singleton x y d : Ord k, Hash k, x~k, y~k, d~v
    ensures get x (singleton y d) == if x == y then Some d else None
    proof
        have get_root x (singleton y d)

# `insert y d t` has `d` at `y`, and `t`'s value at every other key.
internal lemma get_insert x y d t : Ord k, Hash k, x~k, y~k, d~v, t~Tree k v
    ensures get x (insert y d t) == if x == y then Some d else get x t
    proof
        have root_ok t
        have ins_ok y d (root t) None None None
        have insert y d t == make (ins y d (hash y) (root t))
        have get_root x t
        have get_root x (insert y d t)
        have ins_get x y d (root t) None None None

# `remove y t` has `t`'s value at every key but `y`, and none at `y`.
internal lemma get_remove x y t : Ord k, Hash k, x~k, y~k, t~Tree k v
    ensures get x (remove y t) == if x == y then None else get x t
    proof
        have root_ok t
        have get_root x t
        have has_root y t
        have find_has y (root t) None None None
        if has y t
            have del_ok y (root t) None None None
            have remove y t == make (del y (root t))
            have get_root x (remove y t)
            have del_get x y (root t) None None None
        else
            have remove y t == t
            have has_get_tree y (root t)
            if x == y
                auto
            else
                auto

# Putting in a key that isn't there adds one to the count.
internal lemma len_insert x d t : Ord k, Hash k, x~k, d~v, t~Tree k v
    ensures len (insert x d t) == if has x t then len t else len t + 1
    proof
        have root_ok t
        have has_root x t
        have ins_ok x d (root t) None None None
        have insert x d t == make (ins x d (hash x) (root t))
        have len_root (insert x d t)
        have ins_count x d (root t) None None None

# Taking out a key that is there takes one off the count.
internal lemma len_remove x t : Ord k, Hash k, x~k, t~Tree k v
    ensures len (remove x t) == if has x t then len t - 1 else len t
    proof
        have root_ok t
        have has_root x t
        if has x t
            have del_ok x (root t) None None None
            have remove x t == make (del x (root t))
            have len_root (remove x t)
            have del_count x (root t) None None None
        else
            have remove x t == t

# A union has the keys of either tree, with `f`'s value where both have
# the key.
internal lemma get_union_with x f s t : Ord k, Hash k, x~k, f~(k -> v -> v -> v), s~Tree k v, t~Tree k v
    ensures get x (union_with f s t) == match get x s
        Some a ->
            match get x t
                Some b -> Some (f x a b)
                None   -> Some a
        None   -> get x t
    proof
        have root_ok s
        have root_ok t
        have union_ok f (root s) (root t) None None None
        have union_with f s t == make (tree_union f (root s) (root t))
        have get_root x s
        have get_root x t
        have get_make x (tree_union f (root s) (root t))
        have union_get x f (root s) (root t) None None None
        have union_match f x (get x (union_with f s t)) (get x s) (get x t)

# `union_value`, written out.
lemma union_match f x g a b : f~(k -> v -> v -> v), x~k, g~Option v, a~Option v, b~Option v, g == union_value f x a b
    ensures g == match a
        Some p ->
            match b
                Some q -> Some (f x p q)
                None   -> Some p
        None   -> b
    proof
        auto

# An intersection has the keys of both trees, with `f`'s value at each.
internal lemma get_inter_with x f s t : Ord k, Hash k, x~k, f~(k -> v -> wv -> uv), s~Tree k v, t~Tree k wv
    ensures get x (inter_with f s t) == match get x s
        Some a ->
            match get x t
                Some b -> Some (f x a b)
                None   -> None
        None   -> None
    proof
        have root_ok s
        have root_ok t
        have inter_ok f (root s) (root t) None None None
        have inter_with f s t == make (tree_inter f (root s) (root t))
        have get_root x s
        have get_root x t
        have get_make x (tree_inter f (root s) (root t))
        have inter_get x f (root s) (root t) None None None
        have inter_match f x (get x (inter_with f s t)) (get x s) (get x t)

# `inter_value`, written out.
lemma inter_match f x g a b : f~(k -> v -> wv -> uv), x~k, g~Option uv, a~Option v, b~Option wv, g == inter_value f x a b
    ensures g == match a
        Some p ->
            match b
                Some q -> Some (f x p q)
                None   -> None
        None   -> None
    proof
        auto

# A difference has the keys of the first tree not in the second.
internal lemma get_difference x s t : Ord k, Hash k, x~k, s~Tree k v, t~Tree k wv
    ensures get x (difference s t) == if has x t then None else get x s
    proof
        have root_ok s
        have root_ok t
        have diff_ok (root s) (root t) None None None
        have difference s t == make (tree_diff (root s) (root t))
        have get_root x s
        have has_root x t
        have get_make x (tree_diff (root s) (root t))
        have diff_get x (root s) (root t) None None None

# `split y t` has the keys before `y`, the value at `y`, and the keys
# after it.
internal lemma get_split x y t : Ord k, Hash k, x~k, y~k, t~Tree k v
    ensures match split y t
        (lo, found, hi) -> get x lo == (if x < y then get x t else None) and found == get y t and
                           get x hi == (if y < x then get x t else None)
    proof
        have root_ok t
        let c = cut y (root t)
        have split_ok y (root t) None None None
        have split_get x y (root t) None None None
        have widen_hi c.lo y None None None
        have widen_lo c.hi y None None None
        have split y t == (make c.lo, c.found, make c.hi)
        have get_root x t
        have get_root y t
        have get_make x c.lo
        have get_make x c.hi
        have split_three x y (get x (make c.lo)) (get x (make c.hi)) c.found (get x t) (get y t) (value x c.lo) (value x c.hi) (value x (root t)) (value y (root t))

# A split's values at `x`, from its treap's: `a` and `b` are the values of
# the parts' treaps, `c` and `e` those of the tree's at `x` and `y`.
lemma split_three x y p q o g h a b c e : Ord k, x~k, y~k, p~Option v, q~Option v, o~Option v, g~Option v, h~Option v,
                                          a~Option v, b~Option v, c~Option v, e~Option v, p == a, q == b, g == c, h == e, o == e,
                                          a == (if lt x y then c else None), b == (if lt y x then c else None)
    ensures p == (if x < y then g else None) and o == h and q == (if y < x then g else None)
    proof
        auto

# `range lo hi t` has the keys of `t` from `lo` up to `hi`, not including
# `hi`.
internal lemma get_range x lo hi t : Ord k, Hash k, x~k, lo~k, hi~k, t~Tree k v, lo <= hi
    ensures get x (range lo hi t) == if lo <= x and x < hi then get x t else None
    proof
        have root_ok t
        have get_root x t
        have range lo hi t == make (range_tree lo hi (root t))
        have get_make x (range_tree lo hi (root t))
        have range_get x lo hi (root t)

# `filter p t` has the keys of `t` whose values satisfy `p`.
internal lemma get_filter x p t : Ord k, Hash k, x~k, p~(k -> v -> Bool), t~Tree k v
    ensures get x (filter p t) == match get x t
        Some a -> if p x a then Some a else None
        None   -> None
    proof
        have root_ok t
        have filter_ok p (root t) None None None
        have filter p t == make (tree_filter p (root t))
        have get_root x t
        have get_root x (filter p t)
        have filter_get x p (root t) None None None

# `map_with_key f t` has `f x a` where `t` has `a` at `x`.
internal lemma get_map x f t : Ord k, Hash k, x~k, f~(k -> v -> wv), t~Tree k v
    ensures get x (map_with_key f t) == match get x t
        Some a -> Some (f x a)
        None   -> None
    proof
        have root_ok t
        have map_ok f (root t) None None None
        have map_with_key f t == make (tree_map f (root t))
        have get_root x t
        have get_root x (map_with_key f t)
        have map_get x f (root t)

# `from ps` has, at each key, the last value `ps` gives it.
internal lemma get_from x ps : Ord k, Hash k, x~k, ps~List (k, v)
    ensures get x (from ps) == list.lookup x (list.reverse ps)
    proof
        have last_lookup x ps
        let ys = dedupe ps
        have dedupe_last x ps
        if chain None ys
            let b = build (Seq.len ys) ys
            have build_all ys
            have build_get x (Seq.len ys) ys None
            have from ps == make b.tree
            have get_root x (make b.tree)
        else
            have insert_all_get x ps empty
            have get_empty x v
            have from ps == insert_all ps empty

# `first t` is the smallest key of `t`, with its value; it is `None` only
# for the empty tree.
internal lemma first_get x t : Ord k, Hash k, x~k, t~Tree k v
    ensures match first t
        None        -> get x t == None
        Some (m, d) -> get m t == Some d and (has x t implies m <= x)
    proof
        have pop_get x t
        have has_get x t
        match t
            Tree n z ->
                match z
                    Step y d r up hy ->
                        have pop_get y t
                        have cmp x y
                    _                -> auto

# `last t` is the largest key of `t`, with its value; it is `None` only for
# the empty tree.
internal lemma last_get x t : Ord k, Hash k, x~k, t~Tree k v
    ensures match last t
        None        -> get x t == None
        Some (m, d) -> get m t == Some d and (has x t implies x <= m)
    proof
        have root_ok t
        have get_root x t
        have has_root x t
        match t
            Tree n z ->
                have has_close x z Leaf
                have peak_get x z Leaf
                have last t == peak z
                have root t == close z Leaf
                match last t
                    Some (m, d) ->
                        have get_root m t
                        have get_close m z Leaf
                        have last_three (get m t) (value m (root t)) (value m z) d (has x t) (has_key x (root t)) (x <= m)
                    None        -> have get_close x z Leaf

# What the largest key of a path says of its tree: `g` and `c` are the
# values at the key of the tree and of the path's tree, `z` that of the
# path, `h` and `a` whether they have another key, `b` whether that key is
# before or with the largest.
lemma last_three g c z d h a b : g~Option v, c~Option v, z~Option v, d~v, h~Bool, a~Bool, b~Bool, g == c, c == either None z,
                                 z == Some d, h == a, a implies b
    ensures g == Some d and (h implies b)
    proof
        auto

# `pop` gives the smallest key, its value, and the tree of the others.
internal lemma pop_get x t : Ord k, Hash k, x~k, t~Tree k v
    ensures match pop t
        None              -> get x t == None
        Some (y, d, rest) -> get x t == (if x == y then Some d else get x rest) and (has x rest implies y < x)
    proof
        have get_root x t
        have has_get x t
        match t
            Tree n z ->
                match z
                    Step y d r up hy ->
                        have rest_canonical n y d r up hy
                        let rest = Tree (n - 1) (spine r up)
                        have pop t == Some (y, d, rest)
                        have get_root x rest
                        have has_root x rest
                        have pop_value x y d r up hy
                        if has x rest
                            have pop_after x y d r up hy
                        else
                            auto
                    _                -> have get_close x z Leaf

# The tree of a path whose first step is `y`, at `x`: `y`'s value, or the
# tree's without `y`, where `y`'s right subtree's left spine takes its
# place.
lemma pop_value x y d r up hy : Ord k, Hash k, x~k, y~k, d~v, r~Node k v, up~Node k v, hy~Nat, path up, bare r,
                                ok (tree (Step y d r up hy)) None None None, ok (tree (spine r up)) None None None
    ensures value x (tree (Step y d r up hy)) == (if x == y then Some d else value x (tree (spine r up)))
    proof
        have close_spine r up
        have tree (Step y d r up hy) == close up (node Leaf y d r hy)
        have tree (spine r up) == close up r
        have get_close x up (node Leaf y d r hy)
        have get_close x up r
        have value_first x y d r hy

# A node with no left subtree has its value at its key, and its right
# subtree's elsewhere.
lemma value_first x y d r h : Eq k, x~k, y~k, d~v, r~Node k v, h~Nat
    ensures value x (node Leaf y d r h) == (if x == y then Some d else value x r)
    proof
        auto

# Without the first step `y` of a path, where `y`'s right subtree's left
# spine takes its place, the tree's keys come after `y`.
lemma pop_after x y d r up hy : Ord k, Hash k, x~k, y~k, d~v, r~Node k v, up~Node k v, hy~Nat, path up, bare r,
                                ok (tree (Step y d r up hy)) None None None, has_key x (tree (spine r up))
    ensures lt y x
    proof
        have close_spine r up
        have has_close x up r
        if has_key x up
            have path_after x y up (node Leaf y d r hy)
        else
            have close_focus up (node Leaf y d r hy)
            have node_parts Leaf y d r hy None (first_key up) (first_key up)
            have bound_if x r (Some y) (first_key up) (Some y)

# Trees with the same values at the same keys are equal (`==`): a tree's
# form is decided by its keys and values.
internal lemma ext s t : Ord k, Hash k, s~Tree k v, t~Tree k v, same: forall w : w~k, get w s == get w t
    ensures s == t
    proof
        have root_ok s
        have root_ok t
        have same_trees s t
        have unique (root s) (root t) None None None
        match s
            Tree n z ->
                match t
                    Tree m y ->
                        have count_close z Leaf
                        have spine_close z Leaf
                        have spine_close y Leaf

# ── Treaps ────────────────────────────────────────────────────────────────────

# A treap's nodes, and the steps of a path up one. `Branch l x d r n h`
# holds the key `x` and its value `d`, with the smaller keys in `l`, the
# larger in `r`, and the size `n` of the subtree; `Step x d r up h` holds
# `x` and `d`, the subtree `r` to its right and the rest of the path. `Leaf`
# is the empty tree, and the end of a path. `h` is the key's hash.
enum Node k v
    Leaf
    Branch l x d r n h : l~Node k v, x~k, d~v, r~Node k v, n~Nat, h~Nat
    Step x d r up h    : x~k, d~v, r~Node k v, up~Node k v, h~Nat

# A tree with `l` and `r` under `x`, recording its size.
fn node l x d r h -> t : l~Node k v, x~k, d~v, r~Node k v, h~Nat, t~Node k v
    Branch l x d r (weight l + weight r + 1) h

# The number of keys of a tree, as its root records it.
fn weight t -> n : t~Node k v, n~Nat
    match t
        Branch _ _ _ _ n _ -> n
        _                  -> 0

# `x` comes strictly before `y`.
fn lt x y -> r : Ord k, x~k, y~k, r~Bool
    not (le y x)

# The priority `(hx, x)` is below `(hy, y)`: by hash, then by `Ord`. Code
# compares the hashes nodes keep; proofs, those of the keys.
fn prio_lt hx x hy y -> r : Ord k, hx~Nat, x~k, hy~Nat, y~k, r~Bool
    hx < hy or (hx == hy and lt x y)

# `x`'s priority is below `y`'s: priorities are `(hash x, x)`.
fn below x y -> r : Ord k, Hash k, x~k, y~k, r~Bool
    prio_lt (hash x) x (hash y) y

# `x` comes after the lower bound `lo`, if there is one.
fn after lo x -> r : Ord k, lo~Option k, x~k, r~Bool
    match lo
        Some b -> lt b x
        None   -> True

# `x` comes before the upper bound `hi`, if there is one.
fn before x hi -> r : Ord k, x~k, hi~Option k, r~Bool
    match hi
        Some b -> lt x b
        None   -> True

# `x`'s priority is below `top`'s, if there is one.
fn under x top -> r : Ord k, Hash k, x~k, top~Option k, r~Bool
    match top
        Some p -> below x p
        None   -> True

# The root's priority, if there is a root, is below `top`'s.
fn root_under t top -> r : Ord k, Hash k, t~Node k v, top~Option k, r~Bool
    match t
        Branch _ x _ _ _ _ -> under x top
        _                  -> True

# `t` is a treap of keys between `lo` and `hi` whose priorities are below
# `top`'s: a search tree by `Ord` and a heap by priority, each node
# recording its size and its key's hash.
fn ok t lo hi top -> r : Ord k, Hash k, t~Node k v, lo~Option k, hi~Option k, top~Option k, r~Bool
    match t
        Leaf                -> True
        Branch l x _ r n hx -> after lo x and before x hi and under x top and n == weight l + weight r + 1 and hx == hash x and
                               ok l lo (Some x) (Some x) and ok r (Some x) hi (Some x)
        Step _ _ _ _ _      -> False

# Whether `w` is a key of a tree, or of a path and its subtrees.
fn has_key w t -> r : Eq k, w~k, t~Node k v, r~Bool
    match t
        Leaf               -> False
        Branch l x _ r _ _ -> w == x or has_key w l or has_key w r
        Step x _ r up _    -> w == x or has_key w r or has_key w up

# The first of two values, if there is one, else the second.
fn either a b -> r : a~Option v, b~Option v, r~Option v
    match a
        Some _ -> a
        None   -> b

# The value at `w` in a tree, or in a path and its subtrees.
fn value w t -> r : Eq k, w~k, t~Node k v, r~Option v
    match t
        Leaf               -> None
        Branch l x d r _ _ -> if w == x then Some d else either (value w l) (value w r)
        Step x d r up _    -> if w == x then Some d else either (value w r) (value w up)

# How many keys a tree or a path holds.
fn count t -> n : t~Node k v, n~Nat
    match t
        Leaf               -> 0
        Branch l _ _ r _ _ -> 1 + count l + count r
        Step _ _ r up _    -> 1 + count r + count up

# A tree: no steps in it, and each node recording its size.
fn bare t -> r : t~Node k v, r~Bool
    match t
        Leaf               -> True
        Branch l _ _ r n _ -> n == weight l + weight r + 1 and bare l and bare r
        Step _ _ _ _ _     -> False

# Whether `w` is in the search tree `t`, by comparing on the way down.
fn find w t -> r : Ord k, w~k, t~Node k v, r~Bool
    match t
        Branch l x _ r _ _ ->
            if le w x
                if le x w then True else find w l
            else
                find w r
        _                  -> False

# The value at `w` in the search tree `t`, by comparing on the way down.
fn find_get w t -> r : Ord k, w~k, t~Node k v, r~Option v
    match t
        Branch l x d r _ _ ->
            if le w x
                if le x w then Some d else find_get w l
            else
                find_get w r
        _                  -> None

# A key is in a tree or a path where it has a value there.
lemma has_get_node w t : w~k, t~Node k v
    ensures has_key w t == (value w t != None)
    proof
        match t
            Branch l x _ r _ _ ->
                have has_get_node w l
                have has_get_node w r
            Step x _ r up _    ->
                have has_get_node w r
                have has_get_node w up
            Leaf               -> auto

# ── Orders ────────────────────────────────────────────────────────────────────

# What `Ord` says of two keys.
lemma cmp x y : Ord k, x~k, y~k
    ensures (le x y or le y x) and le x x and le y y and (le x y and le y x implies x == y)
    proof
        have total x y
        have refl x
        have refl y
        if le x y and le y x
            have antisym x y
        else
            auto

# `trans`, for any three keys.
lemma le_trans_if x y z : Ord k, x~k, y~k, z~k
    ensures le x y and le y z implies le x z
    proof
        if le x y and le y z
            have trans x y z
        else
            auto

# Coming strictly before is transitive.
lemma lt_trans x y z : Ord k, x~k, y~k, z~k, lt x y, lt y z
    ensures lt x z
    proof
        have total x y
        have total y z
        have trans x y z
        if le z x
            have trans z x y
        else
            auto

# `lt_trans`, for any three keys.
lemma lt_trans_if x y z : Ord k, x~k, y~k, z~k
    ensures lt x y and lt y z implies lt x z
    proof
        if lt x y and lt y z
            have lt_trans x y z
        else
            auto

# `x` before `y` and `y` before `x` can't both hold, nor `x` before `x`.
lemma lt_asym x y : Ord k, x~k, y~k
    ensures not (lt x y and lt y x) and not (lt x x)
    proof
        have total x y
        have refl x

# Priorities' order is transitive.
lemma below_trans x y z : Ord k, Hash k, x~k, y~k, z~k, below x y, below y z
    ensures below x z
    proof
        if hash x == hash y and hash y == hash z
            have lt_trans x y z
        else
            auto

# Two priorities can't each be below the other, nor one below itself.
lemma below_asym x y : Ord k, Hash k, x~k, y~k
    ensures not (below x y and below y x) and not (below x x)
    proof
        have lt_asym x y

# Different keys have different priorities.
lemma below_total x y : Ord k, Hash k, x~k, y~k, x != y
    ensures below x y or below y x
    proof
        have total x y
        if le x y and le y x
            have antisym x y
        else
            auto

# A key after one after `lo` is after `lo`.
lemma after_trans lo x y : Ord k, lo~Option k, x~k, y~k, after lo x, lt x y
    ensures after lo y
    proof
        match lo
            Some b -> have lt_trans b x y
            None   -> auto

# A key before one before `hi` is before `hi`.
lemma before_trans x y hi : Ord k, x~k, y~k, hi~Option k, lt x y, before y hi
    ensures before x hi
    proof
        match hi
            Some b -> have lt_trans x y b
            None   -> auto

# A key below one below `top` is below `top`.
lemma under_trans x y top : Ord k, Hash k, x~k, y~k, top~Option k, below x y, under y top
    ensures under x top
    proof
        match top
            Some p -> have below_trans x y p
            None   -> auto

# ── Bounds ────────────────────────────────────────────────────────────────────

# Every key of a treap is within its bounds.
lemma bound w t lo hi top : Ord k, Hash k, w~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top, has_key w t
    ensures after lo w and before w hi and under w top
    proof
        match t
            Branch l x _ r _ _ ->
                if w == x
                    auto
                else if has_key w l
                    have bound w l lo (Some x) (Some x)
                    have before_trans w x hi
                    have under_trans w x top
                else
                    have bound w r (Some x) hi (Some x)
                    have after_trans lo x w
                    have under_trans w x top
            _                  -> auto

# `bound`, for any `w`.
lemma bound_if w t lo hi top : Ord k, Hash k, w~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures has_key w t implies after lo w and before w hi and under w top
    proof
        if has_key w t
            have bound w t lo hi top
        else
            auto

# A key outside a treap's bounds has no value in it.
lemma value_out w t lo hi top : Ord k, Hash k, w~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures not (after lo w and before w hi) implies value w t == None
    proof
        have bound_if w t lo hi top
        have has_get_node w t

# A treap's node built again with `node` is the same node: its size is
# right.
lemma node_same t lo hi top : Ord k, Hash k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures match t
        Branch l x d r _ hx -> node l x d r hx == t
        _                   -> True
    proof
        auto

# Treaps on either side of `x`, below its priority, under `x` make a treap.
lemma node_ok l x d r lo hi top : Ord k, Hash k, l~Node k v, x~k, d~v, r~Node k v, lo~Option k, hi~Option k, top~Option k,
                                  ok l lo (Some x) (Some x), ok r (Some x) hi (Some x), after lo x, before x hi, under x top
    ensures ok (node l x d r (hash x)) lo hi top
    proof
        auto

# What a treap built with `node` says of its parts.
lemma node_parts l x d r h lo hi top : Ord k, Hash k, l~Node k v, x~k, d~v, r~Node k v, h~Nat, lo~Option k, hi~Option k, top~Option k,
                                       ok (node l x d r h) lo hi top
    ensures ok l lo (Some x) (Some x) and ok r (Some x) hi (Some x) and after lo x and before x hi and under x top and h == hash x
    proof
        auto

# A node built with `node` has its key and its subtrees' keys.
lemma has_node w l x d r h : Eq k, w~k, l~Node k v, x~k, d~v, r~Node k v, h~Nat
    ensures has_key w (node l x d r h) == (w == x or has_key w l or has_key w r)
    proof
        auto

# A treap's node has its value at its key, and its subtrees' elsewhere: at
# most one of them has a key.
lemma value_node w l x d r lo hi top : Ord k, Hash k, w~k, l~Node k v, x~k, d~v, r~Node k v, lo~Option k, hi~Option k, top~Option k,
                                       ok l lo (Some x) (Some x), ok r (Some x) hi (Some x)
    ensures value w (node l x d r (hash x)) == if w == x then Some d else if lt w x then value w l else value w r
    proof
        have value_out w l lo (Some x) (Some x)
        have value_out w r (Some x) hi (Some x)
        have cmp w x
        have lt_asym w x

# A treap has no steps, and its sizes are right.
lemma ok_bare t lo hi top : Ord k, Hash k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures bare t
    proof
        match t
            Branch l x _ r _ _ ->
                have ok_bare l lo (Some x) (Some x)
                have ok_bare r (Some x) hi (Some x)
            _                  -> auto

# A tree's recorded size is its count.
lemma weight_count t : t~Node k v, bare t
    ensures weight t == count t
    proof
        match t
            Branch l _ _ r _ _ ->
                have weight_count l
                have weight_count r
            _                  -> auto

# Searching finds exactly the keys.
lemma find_has w t lo hi top : Ord k, Hash k, w~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures find w t == has_key w t
    proof
        match t
            Branch l x _ r _ _ ->
                have refl x
                have total w x
                if le w x and le x w
                    have antisym w x
                else if le w x
                    have find_has w l lo (Some x) (Some x)
                    if has_key w r
                        have bound w r (Some x) hi (Some x)
                    else
                        auto
                else
                    have find_has w r (Some x) hi (Some x)
                    if has_key w l
                        have bound w l lo (Some x) (Some x)
                    else
                        auto
            _                  -> auto

# Searching finds exactly the values.
lemma find_get_value w t lo hi top : Ord k, Hash k, w~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures find_get w t == value w t
    proof
        match t
            Branch l x d r _ hx ->
                have node_same t lo hi top
                have value_node w l x d r lo hi top
                have cmp w x
                have find_get_value w l lo (Some x) (Some x)
                have find_get_value w r (Some x) hi (Some x)
            _                   -> auto

# A tree's priority bound is only its root's.
lemma retop t lo hi top q : Ord k, Hash k, t~Node k v, lo~Option k, hi~Option k, top~Option k, q~Option k,
                            ok t lo hi top, root_under t q
    ensures ok t lo hi q
    proof
        auto

# A treap below `p`'s priority is below any priority above `p`'s.
lemma raise t lo hi p q : Ord k, Hash k, t~Node k v, lo~Option k, hi~Option k, p~k, q~Option k, ok t lo hi (Some p), under p q
    ensures ok t lo hi q
    proof
        match t
            Branch _ x _ _ _ _ -> have under_trans x p q
            _                  -> auto

# A treap is within a lower bound below its own.
lemma widen_lo t m lo hi top : Ord k, Hash k, t~Node k v, m~k, lo~Option k, hi~Option k, top~Option k, ok t (Some m) hi top, after lo m
    ensures ok t lo hi top
    proof
        match t
            Branch l x _ r _ _ ->
                have after_trans lo m x
                have widen_lo l m lo (Some x) (Some x)
            _                  -> auto

# A treap is within an upper bound above its own.
lemma widen_hi t m lo hi top : Ord k, Hash k, t~Node k v, m~k, lo~Option k, hi~Option k, top~Option k, ok t lo (Some m) top, before m hi
    ensures ok t lo hi top
    proof
        match t
            Branch l x _ r _ _ ->
                have before_trans x m hi
                have widen_hi r m (Some x) hi (Some x)
            _                  -> auto

# ── Paths ─────────────────────────────────────────────────────────────────────

# A path: steps up to `Leaf`.
fn path z -> r : z~Node k v, r~Bool
    match z
        Leaf               -> True
        Step _ _ _ up _    -> path up
        Branch _ _ _ _ _ _ -> False

# `t`'s left spine as steps put onto the path `z`, down to `t`'s smallest
# key.
fn spine t z -> r : t~Node k v, z~Node k v, r~Node k v
    match t
        Branch l x d r _ hx -> spine l (Step x d r z hx)
        _                   -> z

# The tree a path stands for, with `t` where the path starts.
fn close z t -> r : z~Node k v, t~Node k v, r~Node k v
    match z
        Step x d r up hx -> close up (node t x d r hx)
        _                -> t

# The tree a path stands for.
fn tree z -> t : z~Node k v, t~Node k v
    close z Leaf

# The key at the start of a path, if any: what its focus is below.
fn first_key z -> r : z~Node k v, r~Option k
    match z
        Step x _ _ _ _ -> Some x
        _              -> None

# The key and value at the start of a path, if any.
fn lowest z -> r : z~Node k v, r~Option (k, v)
    match z
        Step x d _ _ _ -> Some (x, d)
        _              -> None

# `z` is the path from the smallest key of a treap of `n` keys.
fn canonical n z -> r : Ord k, Hash k, n~Nat, z~Node k v, r~Bool
    path z and ok (tree z) None None None and count z == n

# An empty path counts nothing.
lemma canonical_count n z : Ord k, Hash k, n~Nat, z~Node k v, canonical n z
    ensures match z
        Step _ _ _ _ _ -> True
        _              -> n == 0
    proof
        auto

# Walking down a tree's left spine and back up gives the tree.
lemma close_spine t z : t~Node k v, z~Node k v, bare t
    ensures close (spine t z) Leaf == close z t
    proof
        match t
            Branch l x d r _ hx -> have close_spine l (Step x d r z hx)
            _                   -> auto

# Walking up a path and back down its left spine gives the path.
lemma spine_close z t : z~Node k v, t~Node k v, path z
    ensures spine (close z t) Leaf == spine t z
    proof
        match z
            Step x d r up hx -> have spine_close up (node t x d r hx)
            _                -> auto

# A spine put onto a path is a path, holding both's keys.
lemma spine_path t z : t~Node k v, z~Node k v, path z, bare t
    ensures path (spine t z) and count (spine t z) == count t + count z
    proof
        match t
            Branch l x d r _ hx -> have spine_path l (Step x d r z hx)
            _                   -> auto

# A path's tree has the path's keys and its focus's.
lemma has_close w z t : w~k, z~Node k v, t~Node k v, path z
    ensures has_key w (close z t) == (has_key w z or has_key w t)
    proof
        match z
            Step x d r up hx -> have has_close w up (node t x d r hx)
            _                -> auto

# A path's tree holds the path's keys and its focus's.
lemma count_close z t : z~Node k v, t~Node k v, path z
    ensures count (close z t) == count z + count t
    proof
        match z
            Step x d r up hx -> have count_close up (node t x d r hx)
            _                -> auto

# Putting a step's right subtree's spine onto the rest of the path makes
# it smaller: what `pop` does.
lemma spine_size w e t z : w~k, e~v, t~Node k v, z~Node k v, bare t
    ensures size (spine t z) < size (Step w e t z 0)
    proof
        match t
            Branch l x d r _ hx -> have spine_size w e l (Step x d r z hx)
            _                   -> auto

# Where a path starts, its tree's keys are before the path's first key and
# below its priority.
lemma close_focus z t : Ord k, Hash k, z~Node k v, t~Node k v, path z, ok (close z t) None None None
    ensures ok t None (first_key z) (first_key z)
    proof
        match z
            Step x d r up hx -> have close_focus up (node t x d r hx)
            _                -> auto

# Another tree within the same bounds may be put where a path starts.
lemma close_replace z t u : Ord k, Hash k, z~Node k v, t~Node k v, u~Node k v, path z,
                            ok (close z t) None None None, ok u None (first_key z) (first_key z)
    ensures ok (close z u) None None None
    proof
        match z
            Step x d r up hx ->
                have close_focus up (node t x d r hx)
                have node_parts t x d r hx None (first_key up) (first_key up)
                have node_ok u x d r None (first_key up) (first_key up)
                have close_replace up (node t x d r hx) (node u x d r hx)
            _                -> auto

# A path's tree has the values of the path and of its focus: they share no
# key.
lemma get_close w z t : Ord k, Hash k, w~k, z~Node k v, t~Node k v, path z, ok (close z t) None None None
    ensures value w (close z t) == either (value w t) (value w z)
    proof
        match z
            Step x d r up hx ->
                let n = node t x d r hx
                have close_focus up n
                have node_parts t x d r hx None (first_key up) (first_key up)
                have get_close w up n
                have value_node w t x d r None (first_key up) (Some x)
                have value_out w t None (Some x) (Some x)
                have value_out w r (Some x) (first_key up) (Some x)
                have above_path w up n
                have has_get_node w up
                have cmp w x
                have lt_asym w x
                let p = value w (close z t)
                match up
                    Step y _ _ _ _ ->
                        have le_trans_if y w x
                        have close_three w x d p (value w n) (value w up) (value w t) (value w r) (value w z)
                    _              -> have close_three w x d p (value w n) (value w up) (value w t) (value w r) (value w z)
            _                -> auto

# A path's tree's value at `w`, from its first step `x`: `p` is the tree's,
# `n` that of the node at `x`, `u` that of the rest of the path, `t` and
# `r` those of the focus and the right subtree, `z` that of the path.
lemma close_three w x d p n u t r z : Ord k, w~k, x~k, d~v, p~Option v, n~Option v, u~Option v, t~Option v, r~Option v, z~Option v,
                                      p == either n u, n == (if w == x then Some d else if lt w x then t else r),
                                      z == (if w == x then Some d else either r u), not (lt w x) implies t == None,
                                      not (lt x w) implies r == None and u == None
    ensures p == either t z
    proof
        have cmp w x
        have lt_asym w x

# Whether `w` is in the tree the path `z` stands for, without building it:
# up the path while the next step's key is at most `w`, then down the
# subtree to the right.
fn seek w z -> r : Ord k, w~k, z~Node k v, r~Bool
    match z
        Step x _ r up _ ->
            if le w x
                le x w
            else
                match up
                    Step y _ _ _ _ -> if le y w then seek w up else find w r
                    _              -> find w r
        _               -> False

# The value at `w` in the tree the path `z` stands for, the same way.
fn seek_get w z -> r : Ord k, w~k, z~Node k v, r~Option v
    match z
        Step x d r up _ ->
            if le w x
                if le x w then Some d else None
            else
                match up
                    Step y _ _ _ _ -> if le y w then seek_get w up else find_get w r
                    _              -> find_get w r
        _               -> None

# Searching a path finds exactly its keys.
lemma seek_has w z t : Ord k, Hash k, w~k, z~Node k v, t~Node k v, path z, ok (close z t) None None None
    ensures seek w z == has_key w z
    proof
        match z
            Step x d r up hx ->
                have cmp w x
                have lt_asym w x
                have close_focus up (node t x d r hx)
                have find_has w r (Some x) (first_key up) (Some x)
                have bound_if w r (Some x) (first_key up) (Some x)
                have above_path w up (node t x d r hx)
                match up
                    Step y _ _ _ _ ->
                        have cmp w y
                        have lt_asym w y
                        have lt_trans_if w x y
                        have seek_has w up (node t x d r hx)
                    _              -> auto
            _                -> auto

# Searching a path finds exactly its values.
lemma seek_get_get w z t : Ord k, Hash k, w~k, z~Node k v, t~Node k v, path z, ok (close z t) None None None
    ensures seek_get w z == value w z
    proof
        match z
            Step x d r up hx ->
                have cmp w x
                have lt_asym w x
                have close_focus up (node t x d r hx)
                have find_get_value w r (Some x) (first_key up) (Some x)
                have value_out w r (Some x) (first_key up) (Some x)
                have above_path w up (node t x d r hx)
                have has_get_node w up
                match up
                    Step y _ _ _ _ ->
                        have cmp w y
                        have lt_asym w y
                        have lt_trans_if w x y
                        have seek_get_get w up (node t x d r hx)
                    _              -> auto
            _                -> auto

# Every key of a path is at least its first, and after its focus's.
lemma above_path w z t : Ord k, Hash k, w~k, z~Node k v, t~Node k v, path z, ok (close z t) None None None
    ensures match z
        Step y _ _ _ _ -> has_key w z implies le y w
        _              -> True
    proof
        match z
            Step y d r up hy ->
                have refl y
                have close_focus up (node t y d r hy)
                have bound_if w r (Some y) (first_key up) (Some y)
                have total y w
                if has_key w up
                    have path_after w y up (node t y d r hy)
                else
                    auto
            _                -> auto

# Every key of a path comes after every key of its focus.
lemma path_after w x z t : Ord k, Hash k, w~k, x~k, z~Node k v, t~Node k v, path z, ok (close z t) None None None, has_key w z, has_key x t
    ensures lt x w
    proof
        match z
            Step y d r up hy ->
                have close_focus z t
                have bound x t None (Some y) (Some y)
                have close_focus up (node t y d r hy)
                have bound_if w r (Some y) (first_key up) (Some y)
                have lt_trans_if x y w
                if has_key w up
                    have path_after w x up (node t y d r hy)
                else
                    auto
            _                -> auto

# Taking the smallest key off a tree's path leaves the path of the rest.
lemma rest_canonical n x d r up hx : Ord k, Hash k, n~Nat, x~k, d~v, r~Node k v, up~Node k v, hx~Nat,
                                     canonical n (Step x d r up hx)
    ensures n >= 1 and bare r and canonical (n - 1) (spine r up)
    proof
        have close_focus up (node Leaf x d r hx)
        have node_parts Leaf x d r hx None (first_key up) (first_key up)
        have ok_bare r (Some x) (first_key up) (Some x)
        have close_spine r up
        have spine_path r up
        have widen_lo r x None (first_key up) (Some x)
        have raise r None (first_key up) x (first_key up)
        have close_replace up (node Leaf x d r hx) r
        have spine_close up r

# ── Cutting, joining, putting in and taking out ───────────────────────────────

# A tree cut at a key: the keys before it, its value if it was there, and
# the keys after it.
record Cut k v
    lo~Node k v
    found~Option v
    hi~Node k v

# `t` cut at `p`, in time proportional to its depth.
fn cut p t -> c : Ord k, p~k, t~Node k v, c~Cut k v
    match t
        Branch l x d r _ hx ->
            if le p x
                if le x p
                    Cut l (Some d) r
                else
                    let c = cut p l
                    Cut c.lo c.found (node c.hi x d r hx)
            else
                let c = cut p r
                Cut (node l x d c.lo hx) c.found c.hi
        _                   -> Cut Leaf None Leaf

# 1 for a value, 0 for none.
fn bit o -> n : o~Option v, n~Nat
    match o
        Some _ -> 1
        None   -> 0

# A cut has at most as many keys as the tree, whatever the tree.
lemma split_le p t : Ord k, p~k, t~Node k v
    ensures count (cut p t).lo + count (cut p t).hi + bit (cut p t).found <= count t
    proof
        match t
            Branch l x d r _ hx ->
                if le p x and le x p
                    auto
                else if le p x
                    let c = cut p l
                    have cut p t == Cut c.lo c.found (node c.hi x d r hx)
                    have split_le p l
                    have count_node c.hi x d r hx
                else
                    let c = cut p r
                    have cut p t == Cut (node l x d c.lo hx) c.found c.hi
                    have split_le p r
                    have count_node l x d c.lo hx
            _                   -> auto

# A cut keeps every key.
lemma split_count p t : Ord k, p~k, t~Node k v, bare t
    ensures count (cut p t).lo + count (cut p t).hi + bit (cut p t).found == count t
    proof
        match t
            Branch l x d r _ hx ->
                if le p x and le x p
                    auto
                else if le p x
                    let c = cut p l
                    have cut p t == Cut c.lo c.found (node c.hi x d r hx)
                    have split_count p l
                else
                    let c = cut p r
                    have cut p t == Cut (node l x d c.lo hx) c.found c.hi
                    have split_count p r
            _                   -> auto

# A cut's pieces are treaps, on either side of where it was cut.
lemma split_ok p t lo hi top : Ord k, Hash k, p~k, t~Node k v, lo~Option k, hi~Option k, top~Option k,
                               ok t lo hi top, after lo p, before p hi
    ensures ok (cut p t).lo lo (Some p) top and ok (cut p t).hi (Some p) hi top
    proof
        match t
            Branch l x d r _ hx ->
                have refl x
                have total p x
                if le p x and le x p
                    have antisym p x
                    have raise l lo (Some x) x top
                    have raise r (Some x) hi x top
                else if le p x
                    let c = cut p l
                    have cut p t == Cut c.lo c.found (node c.hi x d r hx)
                    have split_ok p l lo (Some x) (Some x)
                    have raise c.lo lo (Some p) x top
                    have node_ok c.hi x d r (Some p) hi top
                else
                    let c = cut p r
                    have cut p t == Cut (node l x d c.lo hx) c.found c.hi
                    have split_ok p r (Some x) hi (Some x)
                    have raise c.hi (Some p) hi x top
                    have node_ok l x d c.lo lo (Some p) top
            _                   -> auto

# A cut's pieces hold the keys before and after where it was cut.
lemma split_has w p t lo hi top : Ord k, Hash k, w~k, p~k, t~Node k v, lo~Option k, hi~Option k, top~Option k,
                                  ok t lo hi top
    ensures has_key w (cut p t).lo == (has_key w t and lt w p) and has_key w (cut p t).hi == (has_key w t and lt p w)
    proof
        match t
            Branch l x d r _ hx ->
                have refl x
                have total p x
                have lt_asym w x
                have lt_asym p x
                have lt_asym w p
                have bound_if w l lo (Some x) (Some x)
                have bound_if w r (Some x) hi (Some x)
                if le p x and le x p
                    have antisym p x
                else if le p x
                    let c = cut p l
                    have cut p t == Cut c.lo c.found (node c.hi x d r hx)
                    have split_has w p l lo (Some x) (Some x)
                    have has_split w t lo hi top
                    have has_node w c.hi x d r hx
                    have has_left w p x (has_key w t) (has_key w l) (has_key w r) (has_key w c.lo) (has_key w c.hi) (has_key w (cut p t).hi)
                else
                    let c = cut p r
                    have cut p t == Cut (node l x d c.lo hx) c.found c.hi
                    have split_has w p r (Some x) hi (Some x)
                    have has_split w t lo hi top
                    have has_node w l x d c.lo hx
                    have has_right w p x (has_key w t) (has_key w l) (has_key w r) (has_key w c.lo) (has_key w c.hi) (has_key w (cut p t).lo)
            _                   -> auto

# The keys of a tree cut at `p` before its root's key `x`, from those of
# the root's left subtree, cut at `p`: `t`, `l` and `r` say whether the
# tree and its subtrees have `w`, `cl` and `ch` whether the left subtree's
# cut has it, `h` whether the tree's cut after `p` has it.
lemma has_left w p x t l r cl ch h : Ord k, w~k, p~k, x~k, t~Bool, l~Bool, r~Bool, cl~Bool, ch~Bool, h~Bool, lt p x,
                                     t == (if w == x then True else if lt w x then l else r), cl == (l and lt w p),
                                     ch == (l and lt p w), h == (w == x or ch or r), l implies lt w x, r implies lt x w
    ensures cl == (t and lt w p) and h == (t and lt p w)
    proof
        have lt_trans_if w p x
        have lt_trans_if p x w
        have cmp w p
        have cmp w x
        have lt_asym w p
        have lt_asym w x

# The keys of a tree cut at `p` after its root's key `x`, from those of the
# root's right subtree, cut at `p`, as `has_left`: `h` says whether the
# tree's cut before `p` has `w`.
lemma has_right w p x t l r cl ch h : Ord k, w~k, p~k, x~k, t~Bool, l~Bool, r~Bool, cl~Bool, ch~Bool, h~Bool, lt x p,
                                      t == (if w == x then True else if lt w x then l else r), cl == (r and lt w p),
                                      ch == (r and lt p w), h == (w == x or l or cl), l implies lt w x, r implies lt x w
    ensures h == (t and lt w p) and ch == (t and lt p w)
    proof
        have lt_trans_if x p w
        have lt_trans_if w x p
        have cmp w p
        have cmp w x
        have lt_asym w p
        have lt_asym w x

# A cut's pieces hold the values before and after where it was cut, and
# it finds the value at the key it was cut at.
lemma split_get w p t lo hi top : Ord k, Hash k, w~k, p~k, t~Node k v, lo~Option k, hi~Option k, top~Option k,
                                  ok t lo hi top, after lo p, before p hi
    ensures value w (cut p t).lo == (if lt w p then value w t else None) and
            value w (cut p t).hi == (if lt p w then value w t else None) and (cut p t).found == value p t
    proof
        match t
            Branch l x d r _ hx ->
                have node_same t lo hi top
                have value_split p t lo hi top
                have cmp p x
                have lt_asym p x
                if le p x and le x p
                    have p == x
                    have cut p t == Cut l (Some d) r
                    have value_split w t lo hi top
                    have value_out w l lo (Some x) (Some x)
                    have value_out w r (Some x) hi (Some x)
                    have cmp w x
                    have lt_asym w x
                else if le p x
                    let c = cut p l
                    have cut p t == Cut c.lo c.found (node c.hi x d r hx)
                    have split_get w p l lo (Some x) (Some x)
                    have split_ok p l lo (Some x) (Some x)
                    have value_split w t lo hi top
                    have value_node w c.hi x d r (Some p) hi top
                    have cut_left w p x d (value w t) (value w l) (value w r) (value w c.lo) (value w c.hi) (value w (cut p t).hi)
                else
                    let c = cut p r
                    have cut p t == Cut (node l x d c.lo hx) c.found c.hi
                    have split_get w p r (Some x) hi (Some x)
                    have split_ok p r (Some x) hi (Some x)
                    have value_split w t lo hi top
                    have value_node w l x d c.lo lo (Some p) top
                    have cut_right w p x d (value w t) (value w l) (value w r) (value w c.lo) (value w c.hi) (value w (cut p t).lo)
            _                   -> auto

# The values of a tree cut at `p` before its root's key `x`, from those of
# the root's left subtree, cut at `p`: `t`, `l` and `r` are the values at
# `w` of the tree and its subtrees, `cl` and `ch` those of the left
# subtree's cut, `h` that of the tree's cut after `p`.
lemma cut_left w p x d t l r cl ch h : Ord k, w~k, p~k, x~k, d~v, t~Option v, l~Option v, r~Option v, cl~Option v, ch~Option v, h~Option v,
                                       lt p x, t == (if w == x then Some d else if lt w x then l else r),
                                       cl == (if lt w p then l else None), ch == (if lt p w then l else None),
                                       h == (if w == x then Some d else if lt w x then ch else r)
    ensures cl == (if lt w p then t else None) and h == (if lt p w then t else None)
    proof
        have lt_trans_if w p x
        have lt_trans_if p x w
        have cmp w p
        have cmp w x
        have lt_asym w p
        have lt_asym w x

# The values of a tree cut at `p` after its root's key `x`, from those of
# the root's right subtree, cut at `p`, as `cut_left`: `h` is that of the
# tree's cut before `p`.
lemma cut_right w p x d t l r cl ch h : Ord k, w~k, p~k, x~k, d~v, t~Option v, l~Option v, r~Option v, cl~Option v, ch~Option v, h~Option v,
                                        lt x p, t == (if w == x then Some d else if lt w x then l else r),
                                        cl == (if lt w p then r else None), ch == (if lt p w then r else None),
                                        h == (if w == x then Some d else if lt w x then l else cl)
    ensures h == (if lt w p then t else None) and ch == (if lt p w then t else None)
    proof
        have lt_trans_if x p w
        have lt_trans_if w x p
        have cmp w p
        have cmp w x
        have lt_asym w p
        have lt_asym w x

# The treap of `l`'s and `r`'s keys, for `l`'s all before `r`'s, in time
# proportional to their depths.
fn join l r -> t : Ord k, Hash k, l~Node k v, r~Node k v, t~Node k v
    match l
        Branch a x d b _ hx ->
            match r
                Branch c y e f _ hy ->
                    if prio_lt hy y hx x
                        node a x d (join b r) hx
                    else
                        node (join l c) y e f hy
                _                   -> l
        _                   -> r

# A join holds the keys of both.
lemma join_has w l r : Ord k, Hash k, w~k, l~Node k v, r~Node k v, bare l, bare r
    ensures has_key w (join l r) == (has_key w l or has_key w r) and count (join l r) == count l + count r
    proof
        match l
            Branch a x d b _ hx ->
                match r
                    Branch c y e f _ hy ->
                        if prio_lt hy y hx x
                            have join_has w b r
                            have join l r == node a x d (join b r) hx
                            have has_node w a x d (join b r) hx
                            have count_node a x d (join b r) hx
                        else
                            have join_has w l c
                            have join l r == node (join l c) y e f hy
                            have has_node w (join l c) y e f hy
                            have count_node (join l c) y e f hy
                    _                   -> auto
            _                   -> auto

# Joining treaps on either side of `m` gives a treap.
lemma join_ok l r m lo hi top : Ord k, Hash k, l~Node k v, r~Node k v, m~k, lo~Option k, hi~Option k, top~Option k,
                                ok l lo (Some m) top, ok r (Some m) hi top, after lo m, before m hi
    ensures ok (join l r) lo hi top
    proof
        match l
            Branch a x d b _ hx ->
                match r
                    Branch c y e f _ hy ->
                        if below y x
                            have hx == hash x
                            have retop r (Some m) hi top (Some x)
                            have join_ok b r m (Some x) hi (Some x)
                            have before_trans x m hi
                            have join l r == node a x d (join b r) hx
                            have node_ok a x d (join b r) lo hi top
                        else
                            have hy == hash y
                            have lt_trans x m y
                            have lt_asym x y
                            have below_total x y
                            have retop l lo (Some m) top (Some y)
                            have join_ok l c m lo (Some y) (Some y)
                            have after_trans lo m y
                            have join l r == node (join l c) y e f hy
                            have node_ok (join l c) y e f lo hi top
                    _                   -> have widen_hi l m lo hi top
            _                   -> have widen_lo r m lo hi top

# A join of treaps on either side of `m` holds the values of both.
lemma join_get w l r m lo hi top : Ord k, Hash k, w~k, l~Node k v, r~Node k v, m~k, lo~Option k, hi~Option k, top~Option k,
                                   ok l lo (Some m) top, ok r (Some m) hi top, after lo m, before m hi
    ensures value w (join l r) == either (value w l) (value w r)
    proof
        match l
            Branch a x d b _ hx ->
                match r
                    Branch c y e f _ hy ->
                        if below y x
                            let j = join b r
                            have hx == hash x
                            have value_out w r (Some m) hi top
                            have retop r (Some m) hi top (Some x)
                            have join_ok b r m (Some x) hi (Some x)
                            have join_get w b r m (Some x) hi (Some x)
                            have before_trans x m hi
                            have join l r == node a x d j hx
                            have value_node w a x d j lo hi top
                            have value_split w l lo (Some m) top
                            have join_before w x m d (value w (join l r)) (value w l) (value w r) (value w a) (value w b) (value w j)
                        else
                            let j = join l c
                            have hy == hash y
                            have value_out w l lo (Some m) top
                            have lt_trans x m y
                            have lt_asym x y
                            have below_total x y
                            have retop l lo (Some m) top (Some y)
                            have join_ok l c m lo (Some y) (Some y)
                            have join_get w l c m lo (Some y) (Some y)
                            have after_trans lo m y
                            have join l r == node j y e f hy
                            have value_node w j y e f lo hi top
                            have value_split w r (Some m) hi top
                            have join_after w y m e (value w (join l r)) (value w l) (value w r) (value w c) (value w f) (value w j)
                    _                   -> auto
            _                   -> auto

# A join whose root is the left tree's, `x`, before `m`: `p`, `l` and `r`
# are the values at `w` of the join and the trees, `a` and `b` those of the
# left tree's subtrees, `j` that of the join of its right subtree with the
# right tree.
lemma join_before w x m d p l r a b j : Ord k, w~k, x~k, m~k, d~v, p~Option v, l~Option v, r~Option v, a~Option v, b~Option v, j~Option v,
                                        lt x m, not (after (Some m) w and before w None) implies r == None,
                                        p == (if w == x then Some d else if lt w x then a else j), j == either b r,
                                        l == (if w == x then Some d else if lt w x then a else b)
    ensures p == either l r
    proof
        have lt_trans_if w x m
        have lt_asym w m

# A join whose root is the right tree's, `y`, after `m`, as `join_before`:
# `c` and `f` are the values of the right tree's subtrees, `j` that of the
# join of the left tree with its left subtree.
lemma join_after w y m e p l r c f j : Ord k, w~k, y~k, m~k, e~v, p~Option v, l~Option v, r~Option v, c~Option v, f~Option v, j~Option v,
                                       lt m y, not (after None w and before w (Some m)) implies l == None,
                                       p == (if w == y then Some e else if lt w y then j else f), j == either l c,
                                       r == (if w == y then Some e else if lt w y then c else f)
    ensures p == either l r
    proof
        have lt_trans_if m y w
        have lt_asym w m
        have cmp w y

# `t` with `d` at `x`: down to where `x`'s priority is above the subtree's,
# then the subtree cut at `x`, under it; or to `x`, whose value is replaced.
fn ins x d hx t -> u : Ord k, Hash k, x~k, d~v, hx~Nat, t~Node k v, u~Node k v
    match t
        Branch l y e r n hy ->
            if prio_lt hy y hx x
                let c = cut x t
                node c.lo x d c.hi hx
            else if le x y
                if le y x then Branch l y d r n hy else node (ins x d hx l) y e r hy
            else
                node l y e (ins x d hx r) hy
        _                   -> node Leaf x d Leaf hx

# A node counts its subtrees' keys and its own.
lemma count_node l x d r h : l~Node k v, x~k, d~v, r~Node k v, h~Nat
    ensures count (node l x d r h) == count l + count r + 1

# `ins` at a branch whose priority is below `x`'s: the branch cut at `x`,
# under `x`.
lemma ins_cut x d hx t : Ord k, Hash k, x~k, d~v, hx~Nat, t~Node k v,
                         match t
                             Branch _ y _ _ _ hy -> prio_lt hy y hx x
                             _                   -> False
    ensures ins x d hx t == node (cut x t).lo x d (cut x t).hi hx

# `ins` at a branch, of a key before the branch's: into the left.
lemma ins_left x d hx l y e r n hy : Ord k, Hash k, x~k, d~v, hx~Nat, l~Node k v, y~k, e~v, r~Node k v, n~Nat, hy~Nat
    ensures if not (prio_lt hy y hx x) and le x y and not (le y x)
        ins x d hx (Branch l y e r n hy) == node (ins x d hx l) y e r hy
    else
        True

# `ins` at a branch, of a key after the branch's: into the right.
lemma ins_right x d hx l y e r n hy : Ord k, Hash k, x~k, d~v, hx~Nat, l~Node k v, y~k, e~v, r~Node k v, n~Nat, hy~Nat
    ensures if not (prio_lt hy y hx x) and not (le x y)
        ins x d hx (Branch l y e r n hy) == node l y e (ins x d hx r) hy
    else
        True

# `ins` at a branch of the same key: its value replaced.
lemma ins_same x d hx l y e r n hy : Ord k, Hash k, x~k, d~v, hx~Nat, l~Node k v, y~k, e~v, r~Node k v, n~Nat, hy~Nat,
                                     not (prio_lt hy y hx x), le x y, le y x
    ensures ins x d hx (Branch l y e r n hy) == Branch l y d r n hy and
            count (ins x d hx (Branch l y e r n hy)) == count (Branch l y e r n hy)

# Putting a key in gives a treap that has it.
lemma ins_ok x d t lo hi top : Ord k, Hash k, x~k, d~v, t~Node k v, lo~Option k, hi~Option k, top~Option k,
                               ok t lo hi top, after lo x, before x hi, under x top
    ensures ok (ins x d (hash x) t) lo hi top
    proof
        match t
            Branch l y e r n hy ->
                have refl y
                have total x y
                if below y x
                    have hy == hash y
                    have retop t lo hi top (Some x)
                    have split_ok x t lo hi (Some x)
                    have ins_cut x d (hash x) t
                    have node_ok (cut x t).lo x d (cut x t).hi lo hi top
                else if le x y and le y x
                    have antisym x y
                else if le x y
                    have below_total x y
                    have ins_ok x d l lo (Some y) (Some y)
                    have ins_left x d (hash x) l y e r n hy
                    have node_ok (ins x d (hash x) l) y e r lo hi top
                else
                    have below_total x y
                    have ins_ok x d r (Some y) hi (Some y)
                    have ins_right x d (hash x) l y e r n hy
                    have node_ok l y e (ins x d (hash x) r) lo hi top
            _                   -> auto

# Putting a key in sets its value, and keeps the others'.
lemma ins_get w x d t lo hi top : Ord k, Hash k, w~k, x~k, d~v, t~Node k v, lo~Option k, hi~Option k, top~Option k,
                                  ok t lo hi top, after lo x, before x hi, under x top
    ensures value w (ins x d (hash x) t) == if w == x then Some d else value w t
    proof
        match t
            Branch l y e r n hy ->
                have hy == hash y
                have refl y
                have total x y
                have value_split w t lo hi top
                if prio_lt hy y (hash x) x
                    let c = cut x t
                    have split_ok x t lo hi (Some x)
                    have cut_split w x t lo hi (Some x)
                    have ins_cut x d (hash x) t
                    have value_node w c.lo x d c.hi lo hi top
                    have ins_root w x d (value w (ins x d (hash x) t)) (value w t) c.found (value w c.lo) (value w c.hi)
                else if le x y and le y x
                    have antisym x y
                    have ins_same x d (hash x) l y e r n hy
                else if le x y
                    let u = ins x d (hash x) l
                    have ins_ok x d l lo (Some y) (Some y)
                    have ins_get w x d l lo (Some y) (Some y)
                    have ins_left x d (hash x) l y e r n hy
                    have value_node w u y e r lo hi top
                    have put_before w x y (Some d) e (value w (ins x d (hash x) t)) (value w t) (value w u) (value w l) (value w r)
                else
                    let u = ins x d (hash x) r
                    have ins_ok x d r (Some y) hi (Some y)
                    have ins_get w x d r (Some y) hi (Some y)
                    have ins_right x d (hash x) l y e r n hy
                    have value_node w l y e u lo hi top
                    have put_after w x y (Some d) e (value w (ins x d (hash x) t)) (value w t) (value w u) (value w l) (value w r)
            _                   -> auto

# A value put in at a key `x` that becomes the root: `p` and `t` are the
# values at `w` after and before, `a` and `b` those of the cut's parts.
lemma ins_root w x d p t o a b : Ord k, w~k, x~k, d~v, p~Option v, t~Option v, o~Option v, a~Option v, b~Option v,
                                 p == (if w == x then Some d else if lt w x then a else b),
                                 t == (if w == x then o else if lt w x then a else b)
    ensures p == if w == x then Some d else t
    proof
        auto

# A value put in at a key `x` before a root `y`, into its left subtree, or
# taken out there (`o` is `None`): `p` and `t` are the values at `w` after
# and before, `u` that of the left subtree after, `l` and `r` those of the
# subtrees before.
lemma put_before w x y o e p t u l r : Ord k, w~k, x~k, y~k, o~Option v, e~v, p~Option v, t~Option v, u~Option v, l~Option v, r~Option v,
                                       lt x y, p == (if w == y then Some e else if lt w y then u else r),
                                       u == (if w == x then o else l), t == (if w == y then Some e else if lt w y then l else r)
    ensures p == if w == x then o else t
    proof
        have lt_asym x y

# A value put in at a key `x` after a root `y`, into its right subtree, or
# taken out there, as `put_before`: `u` is that of the right subtree after.
lemma put_after w x y o e p t u l r : Ord k, w~k, x~k, y~k, o~Option v, e~v, p~Option v, t~Option v, u~Option v, l~Option v, r~Option v,
                                      lt y x, p == (if w == y then Some e else if lt w y then l else u),
                                      u == (if w == x then o else r), t == (if w == y then Some e else if lt w y then l else r)
    ensures p == if w == x then o else t
    proof
        have lt_asym x y

# Putting a key in adds one, where it wasn't there.
lemma ins_count x d t lo hi top : Ord k, Hash k, x~k, d~v, t~Node k v, lo~Option k, hi~Option k, top~Option k,
                                  ok t lo hi top, after lo x, before x hi
    ensures count (ins x d (hash x) t) == if has_key x t then count t else count t + 1
    proof
        match t
            Branch l y e r n hy ->
                have ok_bare t lo hi top
                have refl y
                have lt_asym x y
                have bound_if x l lo (Some y) (Some y)
                have bound_if x r (Some y) hi (Some y)
                if prio_lt hy y (hash x) x
                    have split_count x t
                    have split_get x x t lo hi (Some x)
                    have has_get_node x t
                    have ins_cut x d (hash x) t
                    have count_node (cut x t).lo x d (cut x t).hi (hash x)
                    let c = cut x t
                    have count_cut (count (ins x d (hash x) t)) (count c.lo) (count c.hi) c.found (count t) (has_key x t) (value x t)
                else if le x y and le y x
                    have antisym x y
                    have has_key x t
                    have ins_same x d (hash x) l y e r n hy
                else if le x y
                    have has_split x t lo hi top
                    have has_key x t == has_key x l
                    let u = ins x d (hash x) l
                    have ins_count x d l lo (Some y) (Some y)
                    have ins_left x d (hash x) l y e r n hy
                    have count_node u y e r hy
                    have count_side (count (ins x d (hash x) t)) (count u) (count l) (count r) (count t) (has_key x l) (has_key x t)
                else
                    have has_split x t lo hi top
                    have has_key x t == has_key x r
                    let u = ins x d (hash x) r
                    have total x y
                    have ins_count x d r (Some y) hi (Some y)
                    have ins_right x d (hash x) l y e r n hy
                    have count_node l y e u hy
                    have count_side (count (ins x d (hash x) t)) (count u) (count r) (count l) (count t) (has_key x r) (has_key x t)
            _                   -> auto

# Putting a key in at a cut of a tree at it, `n` keys from the tree's `c`,
# where the tree has `g` at the key: one more where it had none.
lemma count_cut n a b o c h g : n~Nat, a~Nat, b~Nat, o~Option v, c~Nat, h~Bool, g~Option v, n == a + b + 1, a + b + bit o == c, o == g,
                                h == (g != None)
    ensures n == if h then c else c + 1
    proof
        auto

# Putting a key into one subtree, `m` keys from `c`, puts it into the
# tree, `n` keys from `t`: one more where the subtree, and so the tree,
# didn't have it.
lemma count_side n m c o t h g : n~Nat, m~Nat, c~Nat, o~Nat, t~Nat, h~Bool, g~Bool, n == m + o + 1,
                                 m == (if h then c else c + 1), t == c + o + 1, g == h
    ensures n == if g then t else t + 1
    proof
        auto

# `t` without `x`: `x`'s subtrees joined in its place.
fn del x t -> u : Ord k, Hash k, x~k, t~Node k v, u~Node k v
    match t
        Branch l y e r _ hy ->
            if le x y
                if le y x then join l r else node (del x l) y e r hy
            else
                node l y e (del x r) hy
        _                   -> t

# Taking a key out gives a treap.
lemma del_ok x t lo hi top : Ord k, Hash k, x~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures ok (del x t) lo hi top
    proof
        match t
            Branch l y _ r _ _ ->
                if le x y and le y x
                    have join_ok l r y lo hi (Some y)
                    have raise (join l r) lo hi y top
                else if le x y
                    have del_ok x l lo (Some y) (Some y)
                else
                    have del_ok x r (Some y) hi (Some y)
            _                  -> auto

# Taking a key out removes its value, and keeps the others'.
lemma del_get w x t lo hi top : Ord k, Hash k, w~k, x~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures value w (del x t) == if w == x then None else value w t
    proof
        match t
            Branch l y e r _ hy ->
                have node_same t lo hi top
                have value_node w l y e r lo hi top
                have cmp w y
                have cmp x y
                have lt_asym w y
                have lt_asym x y
                if le x y and le y x
                    have antisym x y
                    have join_get w l r y lo hi (Some y)
                    have value_out w l lo (Some y) (Some y)
                    have value_out w r (Some y) hi (Some y)
                else if le x y
                    let u = del x l
                    have hy == hash y
                    have value_split w t lo hi top
                    have del_ok x l lo (Some y) (Some y)
                    have del_get w x l lo (Some y) (Some y)
                    have del x t == node u y e r hy
                    have value_node w u y e r lo hi top
                    have put_before w x y None e (value w (del x t)) (value w t) (value w u) (value w l) (value w r)
                else
                    let u = del x r
                    have hy == hash y
                    have value_split w t lo hi top
                    have del_ok x r (Some y) hi (Some y)
                    have del_get w x r (Some y) hi (Some y)
                    have del x t == node l y e u hy
                    have value_node w l y e u lo hi top
                    have put_after w x y None e (value w (del x t)) (value w t) (value w u) (value w l) (value w r)
            _                   -> auto

# Taking a key out takes one off the count where it was there.
lemma del_count x t lo hi top : Ord k, Hash k, x~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures count (del x t) + (if has_key x t then 1 else 0) == count t
    proof
        match t
            Branch l y e r _ hy ->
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
                    have has_split x t lo hi top
                    have has_key x t == has_key x l
                    let u = del x l
                    have del_count x l lo (Some y) (Some y)
                    have del x t == node u y e r hy
                    have count_node u y e r hy
                    have count_less (count (del x t)) (count u) (count l) (count r) (count t) (has_key x l) (has_key x t)
                else
                    have total x y
                    have has_split x t lo hi top
                    have has_key x t == has_key x r
                    let u = del x r
                    have del_count x r (Some y) hi (Some y)
                    have del x t == node l y e u hy
                    have count_node l y e u hy
                    have count_less (count (del x t)) (count u) (count r) (count l) (count t) (has_key x r) (has_key x t)
            _                   -> auto

# Taking a key out of one subtree, `m` keys from `c`, takes it out of the
# tree, `n` keys from `t`: one fewer where the subtree, and so the tree,
# had it.
lemma count_less n m c o t h g : n~Nat, m~Nat, c~Nat, o~Nat, t~Nat, h~Bool, g~Bool, n == m + o + 1,
                                 m + (if h then 1 else 0) == c, t == c + o + 1, g == h
    ensures n + (if g then 1 else 0) == t
    proof
        auto

# The treap of `t`'s keys from `lo` up to `hi`, `hi` not included: `t` cut
# at `lo` and the part after it cut at `hi`, with `lo` put back in where
# `t` has it.
fn range_tree lo hi t -> u : Ord k, Hash k, lo~k, hi~k, t~Node k v, ok t None None None, u~Node k v, ok u None None None
    let a = cut lo t
    have split_ok lo t None None None
    have widen_lo a.hi lo None None None
    let b = cut hi a.hi
    have split_ok hi a.hi None None None
    have widen_hi b.lo hi None None None
    match a.found
        Some d ->
            have ins_ok lo d b.lo None None None
            if lo < hi then ins lo d (hash lo) b.lo else b.lo
        None   -> b.lo

# `range_tree lo hi t` has the values of `t` from `lo` up to `hi`.
lemma range_get x lo hi t : Ord k, Hash k, x~k, lo~k, hi~k, t~Node k v, ok t None None None, lo <= hi
    ensures value x (range_tree lo hi t) == if lo <= x and x < hi then value x t else None
    proof
        have cmp x lo
        have cmp x hi
        have cmp lo hi
        let a = cut lo t
        have split_ok lo t None None None
        have split_get x lo t None None None
        have widen_lo a.hi lo None None None
        let b = cut hi a.hi
        have split_ok hi a.hi None None None
        have split_get x hi a.hi None None None
        have widen_hi b.lo hi None None None
        let u = value x (range_tree lo hi t)
        match a.found
            Some d ->
                if lo < hi
                    have range_tree lo hi t == ins lo d (hash lo) b.lo
                    have ins_get x lo d b.lo None None None
                    have range_three x lo hi d u (value x b.lo) (value x a.hi) (value x t)
                else
                    have range_tree lo hi t == b.lo
                    have range_rest x lo hi u (value x b.lo) (value x a.hi) (value x t)
            None   ->
                have range_tree lo hi t == b.lo
                have range_rest x lo hi u (value x b.lo) (value x a.hi) (value x t)

# A range's value at `x`, where its tree has `d` at `lo`: `u` is the
# range's, `b` and `a` those of the parts the range is cut from, `t` the
# tree's.
lemma range_three x lo hi d u b a t : Ord k, x~k, lo~k, hi~k, d~v, u~Option v, b~Option v, a~Option v, t~Option v, lt lo hi,
                                      u == (if x == lo then Some d else b), b == (if lt x hi then a else None),
                                      a == (if lt lo x then t else None), x == lo implies t == Some d
    ensures u == if lo <= x and x < hi then t else None
    proof
        have cmp x lo
        have lt_asym x lo

# A range's value at `x`, where `lo` isn't put back in, as `range_three`.
lemma range_rest x lo hi u b a t : Ord k, x~k, lo~k, hi~k, u~Option v, b~Option v, a~Option v, t~Option v, lo <= hi, u == b,
                                   b == (if lt x hi then a else None), a == (if lt lo x then t else None),
                                   x == lo and lt lo hi implies t == None
    ensures u == if lo <= x and x < hi then t else None
    proof
        have cmp x lo
        have cmp x hi
        have cmp lo hi
        have lt_asym x lo
        have lt_trans_if lo x hi

# `t` cut after its first `n` keys, by the sizes its nodes record.
fn rank n t -> c : n~Nat, t~Node k v, c~Cut k v
    match t
        Branch l x d r _ hx ->
            if n <= weight l
                let c = rank n l
                Cut c.lo None (node c.hi x d r hx)
            else
                let c = rank (n - weight l - 1) r
                Cut (node l x d c.lo hx) None c.hi
        _                   -> Cut Leaf None Leaf

# Cut by rank, a treap gives two treaps within its bounds, of the first `n`
# keys and the others.
lemma rank_ok n t lo hi top : Ord k, Hash k, n~Nat, t~Node k v, lo~Option k, hi~Option k, top~Option k,
                              ok t lo hi top, n <= weight t
    ensures ok (rank n t).lo lo hi top and ok (rank n t).hi lo hi top and weight (rank n t).lo == n and
            weight (rank n t).lo + weight (rank n t).hi == weight t
    proof
        match t
            Branch l x d r _ hx ->
                have ok_bare t lo hi top
                if n <= weight l
                    let c = rank n l
                    have rank n t == Cut c.lo None (node c.hi x d r hx)
                    have rank_ok n l lo (Some x) (Some x)
                    have widen_hi c.lo x lo hi (Some x)
                    have raise c.lo lo hi x top
                    have node_ok c.hi x d r lo hi top
                else
                    let c = rank (n - weight l - 1) r
                    have rank n t == Cut (node l x d c.lo hx) None c.hi
                    have rank_ok (n - weight l - 1) r (Some x) hi (Some x)
                    have widen_lo c.hi x lo hi (Some x)
                    have raise c.hi lo hi x top
                    have node_ok l x d c.lo lo hi top
                    have weight_node l x d c.lo hx
                    have rank_weights (weight (node l x d c.lo hx)) (weight c.lo) (weight c.hi) (weight l) (weight r) (weight t) n
            _                   -> auto

# A node built with `node` records its size.
lemma weight_node l x d r h : l~Node k v, x~k, d~v, r~Node k v, h~Nat
    ensures weight (node l x d r h) == weight l + weight r + 1
    proof
        auto

# The sizes of a cut by rank `n` past a root: `a` that of the first piece,
# the root's left subtree of `l` keys and the first `b` of its right
# subtree's `r`, `c` that of the other piece.
lemma rank_weights a b c l r t n : a~Nat, b~Nat, c~Nat, l~Nat, r~Nat, t~Nat, n~Nat, n > l, a == l + b + 1, b == n - l - 1, b + c == r,
                                   t == l + r + 1
    ensures a == n and a + c == t
    proof
        auto

# Cut by rank, the tree of the others is no larger than the tree, nor does
# its root record more keys.
lemma rank_size n t : n~Nat, t~Node k v, bare t
    ensures size (rank n t).hi <= size t and weight (rank n t).hi <= weight t
    proof
        match t
            Branch l x d r _ hx ->
                if n <= weight l
                    have rank_size n l
                else
                    have rank_size (n - weight l - 1) r
            _                   -> auto

# Cut by rank after one key or more, the tree of the others holds fewer
# parts than the tree: it is smaller whatever number `h` is with it.
lemma rank_fewer n t h : n~Nat, n > 0, n <= weight t, t~Node k v, h~Nat, bare t
    ensures size ((rank n t).hi, h) < size (t, 0)
    proof
        decreasing size t
        match t
            Branch l x d r _ hx ->
                if n <= weight l
                    have rank_fewer n l (h + weight (node (rank n l).hi x d r hx))
                else
                    have rank_size (n - weight l - 1) r
            _                   -> auto

# The sizes a tree's left spine records, which its steps don't.
fn recorded t -> n : t~Node k v, n~Nat
    match t
        Branch l _ _ _ n _ -> n + recorded l
        _                  -> 0

# A tree's left spine put onto a path holds what the two do, but for the
# sizes the spine recorded.
lemma spine_holds w e t z : w~k, e~v, t~Node k v, z~Node k v, bare t
    ensures size (Step w e Leaf (spine t z) (recorded t)) == size (Step w e t z 0)
    proof
        match t
            Branch l x d r _ hx -> have spine_holds w e l (Step x d r z hx)
            _                   -> auto

# The spine of a tree of fewer parts than another's is smaller.
lemma spine_fewer w e t u : w~k, e~v, t~Node k v, u~Node k v, bare t, bare u,
                            size (t, recorded u) < size (u, 0)
    ensures size (spine t Leaf) <= size (spine u Leaf)
    proof
        have spine_holds w e t Leaf
        have spine_holds w e u Leaf

# ── Unique representation ─────────────────────────────────────────────────────

# Trees with the same root and the same values have subtrees with the same
# values.
lemma same_parts t1 t2 l1 x d1 r1 l2 d2 r2 lo hi top : Ord k, Hash k, t1~Node k v, t2~Node k v, l1~Node k v, x~k, d1~v, r1~Node k v,
                                                       l2~Node k v, d2~v, r2~Node k v, lo~Option k, hi~Option k, top~Option k,
                                                       t1 == node l1 x d1 r1 (hash x), t2 == node l2 x d2 r2 (hash x),
                                                       ok t1 lo hi top, ok t2 lo hi top, same: forall w : w~k, value w t1 == value w t2
    ensures forall w : w~k, value w l1 == value w l2 and value w r1 == value w r2
    proof
        have same w
        have value_node w l1 x d1 r1 lo hi top
        have value_node w l2 x d2 r2 lo hi top
        have value_out w l1 lo (Some x) (Some x)
        have value_out w r1 (Some x) hi (Some x)
        have value_out w l2 lo (Some x) (Some x)
        have value_out w r2 (Some x) hi (Some x)
        have parts_same w x d1 d2 (value w t1) (value w t2) (value w l1) (value w l2) (value w r1) (value w r2)

# Nodes of one key with the same value at `w`, `v1` and `v2`, have the same
# values there in their subtrees, `l1` and `l2` before the key, `r1` and
# `r2` after it.
lemma parts_same w x d1 d2 v1 v2 l1 l2 r1 r2 : Ord k, w~k, x~k, d1~v, d2~v, v1~Option v, v2~Option v, l1~Option v, l2~Option v,
                                               r1~Option v, r2~Option v, v1 == v2,
                                               v1 == (if w == x then Some d1 else if lt w x then l1 else r1),
                                               v2 == (if w == x then Some d2 else if lt w x then l2 else r2),
                                               not (lt w x) implies l1 == None and l2 == None,
                                               not (lt x w) implies r1 == None and r2 == None
    ensures l1 == l2 and r1 == r2
    proof
        have cmp w x
        have lt_asym w x

# Treaps with the same values are equal: the root is the key of highest
# priority, and so on down (unique representation).
lemma unique t1 t2 lo hi top : Ord k, Hash k, t1~Node k v, t2~Node k v, lo~Option k, hi~Option k, top~Option k,
                               ok t1 lo hi top, ok t2 lo hi top,
                               same: forall w : w~k, value w t1 == value w t2
    ensures t1 == t2
    proof
        match t1
            Branch l1 x1 d1 r1 _ hx1 ->
                have same x1
                have has_get_node x1 t1
                have has_get_node x1 t2
                match t2
                    Branch l2 x2 d2 r2 _ hx2 ->
                        have same x2
                        have has_get_node x2 t1
                        have has_get_node x2 t2
                        have bound_if x1 l2 lo (Some x2) (Some x2)
                        have bound_if x1 r2 (Some x2) hi (Some x2)
                        have bound_if x2 l1 lo (Some x1) (Some x1)
                        have bound_if x2 r1 (Some x1) hi (Some x1)
                        have below_asym x1 x2
                        have node_same t1 lo hi top
                        have node_same t2 lo hi top
                        have x1 == x2
                        have t1 == node l1 x1 d1 r1 (hash x1)
                        have t2 == node l2 x1 d2 r2 (hash x1)
                        have same_parts t1 t2 l1 x1 d1 r1 l2 d2 r2 lo hi top
                        have unique l1 l2 lo (Some x1) (Some x1)
                        have unique r1 r2 (Some x1) hi (Some x1)
                    _                        -> auto
            _                        ->
                match t2
                    Branch _ x2 _ _ _ _ ->
                        have same x2
                        have has_get_node x2 t2
                    _                   -> auto

# Trees with the same values have treaps with the same values.
lemma same_trees s t : Ord k, Hash k, s~Tree k v, t~Tree k v, same: forall w : w~k, get w s == get w t
    ensures forall w : w~k, value w (root s) == value w (root t)
    proof
        have same w
        have get_root w s
        have get_root w t

# ── Trees and their treaps ────────────────────────────────────────────────────

# The treap a tree's path stands for, in time proportional to the path's
# length.
fn root t -> u : Ord k, Hash k, t~Tree k v, u~Node k v
    match t
        Tree _ z -> tree z

# A tree's treap holds as many keys as it counts.
lemma root_ok t : Ord k, Hash k, t~Tree k v
    ensures ok (root t) None None None and count (root t) == len t
    proof
        match t
            Tree n z -> have count_close z Leaf

# The tree of a treap, in time proportional to its left spine.
fn make u -> t : Ord k, Hash k, u~Node k v, ok u None None None, t~Tree k v, root t == u, len t == count u
    have ok_bare u None None None
    have weight_count u
    have close_spine u Leaf
    have spine_path u Leaf
    Tree (weight u) (spine u Leaf)

# A tree's count is its treap's.
lemma len_root t : Ord k, Hash k, t~Tree k v
    ensures len t == count (root t)
    proof
        have root_ok t

# A tree's keys are its treap's.
lemma has_root x t : Ord k, Hash k, x~k, t~Tree k v
    ensures has x t == has_key x (root t)
    proof
        match t
            Tree _ z ->
                have seek_has x z Leaf
                have has_close x z Leaf

# A tree's values are its treap's.
lemma get_root x t : Ord k, Hash k, x~k, t~Tree k v
    ensures get x t == value x (root t)
    proof
        match t
            Tree _ z ->
                have seek_get_get x z Leaf
                have get_close x z Leaf

# A tree made from a treap has the treap's values.
lemma get_make x u : Ord k, Hash k, x~k, u~Node k v, ok u None None None
    ensures get x (make u) == value x u
    proof
        have get_root x (make u)

# A treap's keys are where it has values.
lemma has_get_tree x u : Ord k, Hash k, x~k, u~Node k v
    ensures has_key x u == (value x u != None)
    proof
        have has_get_node x u

# The tree of a treap no larger than a tree's treap is no larger than the
# tree.
lemma make_size u t : Ord k, Hash k, u~Node k v, t~Tree k v, ok u None None None, count u <= len t,
                      size (spine u Leaf) <= size (spine (root t) Leaf)
    ensures size (make u) <= size t
    proof
        have ok_bare u None None None
        have weight_count u
        match t
            Tree n z -> have spine_close z Leaf

# ── Union, intersection, difference ───────────────────────────────────────────

# A node between `a` and `b` with `o`'s value at `x`, where `o` has one;
# else `a` and `b` joined.
fn pick a x o b -> t : Ord k, Hash k, a~Node k v, x~k, o~Option v, b~Node k v, t~Node k v
    match o
        Some d -> node a x d b (hash x)
        None   -> join a b

# A pick has `o` at `x`, `a`'s values before it and `b`'s after it.
lemma pick_get w a x o b lo hi top : Ord k, Hash k, w~k, a~Node k v, x~k, o~Option v, b~Node k v,
                                     lo~Option k, hi~Option k, top~Option k,
                                     ok a lo (Some x) (Some x), ok b (Some x) hi (Some x), after lo x, before x hi
    ensures value w (pick a x o b) == if w == x then o else if lt w x then value w a else value w b
    proof
        match o
            Some d -> have value_node w a x d b lo hi top
            None   ->
                have join_get w a b x lo hi (Some x)
                have value_out w a lo (Some x) (Some x)
                have value_out w b (Some x) hi (Some x)
                have cmp w x
                have lt_asym w x

# A treap's values: its root's at its root, its subtrees' on either side.
lemma value_root w l x d r lo hi top : Ord k, Hash k, w~k, l~Node k v, x~k, d~v, r~Node k v, lo~Option k, hi~Option k, top~Option k,
                                       ok l lo (Some x) (Some x), ok r (Some x) hi (Some x)
    ensures value w l == (if lt w x then value w (node l x d r (hash x)) else None) and
            value w r == (if w != x and not (lt w x) then value w (node l x d r (hash x)) else None) and
            value x (node l x d r (hash x)) == Some d and (lt w x or w == x or lt x w) and not (lt w x and lt x w) and
            not (lt w x and w == x) and not (lt x w and w == x)
    proof
        have value_node w l x d r lo hi top
        have value_out w l lo (Some x) (Some x)
        have value_out w r (Some x) hi (Some x)
        have cmp w x
        have lt_asym w x

# A treap's value at `w`: its root's, or its left or right subtree's, by
# where `w` is from its root's key.
lemma value_split w t lo hi top : Ord k, Hash k, w~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures match t
        Branch l x d r _ _ -> value w t == if w == x then Some d else if lt w x then value w l else value w r
        _                  -> True
    proof
        match t
            Branch l x d r _ _ ->
                have node_same t lo hi top
                have value_node w l x d r lo hi top
            _                  -> auto

# A treap's value at `w`, from its cut at `p`: what the cut found, or the
# value in the part before or after `p`, by where `w` is from `p`.
lemma cut_split w p t lo hi top : Ord k, Hash k, w~k, p~k, t~Node k v, lo~Option k, hi~Option k, top~Option k,
                                  ok t lo hi top, after lo p, before p hi
    ensures value w t == if w == p then (cut p t).found else if lt w p then value w (cut p t).lo else value w (cut p t).hi
    proof
        have split_get w p t lo hi top
        have cmp w p
        have lt_asym w p

# No value where `o` has one, else `d`: a difference's at a key.
fn absent o d -> r : o~Option wv, d~v, r~Option v
    match o
        Some _ -> None
        None   -> Some d

# The value of a union at a key both trees have: `f`, the first tree's
# value first.
fn merge f x d o -> r : f~(k -> v -> v -> v), x~k, d~v, o~Option v, r~v
    match o
        Some e -> f x d e
        None   -> d

# The value of a union at a key both trees have, the second tree's root's.
fn merge_right f x o e -> r : f~(k -> v -> v -> v), x~k, o~Option v, e~v, r~v
    match o
        Some d -> f x d e
        None   -> e

# The treap of the keys of both: the root of higher priority, with the
# other tree cut at it and each side united.
fn tree_union f t1 t2 -> m : Ord k, Hash k, f~(k -> v -> v -> v), t1~Node k v, t2~Node k v, m~Node k v
    decreasing count t1 + count t2
    match t1
        Branch l1 x d1 r1 _ hx ->
            match t2
                Branch l2 y d2 r2 _ hy ->
                    if prio_lt hy y hx x
                        let c = cut x t2
                        have split_le x t2
                        let a = tree_union f l1 c.lo
                        let b = tree_union f r1 c.hi
                        node a x (merge f x d1 c.found) b hx
                    else
                        let c = cut y t1
                        have split_le y t1
                        let a = tree_union f c.lo l2
                        let b = tree_union f c.hi r2
                        node a y (merge_right f y c.found d2) b hy
                _                      -> t1
        _                      -> t2

# A union of treaps is a treap.
lemma union_ok f t1 t2 lo hi top : Ord k, Hash k, f~(k -> v -> v -> v), t1~Node k v, t2~Node k v, lo~Option k, hi~Option k, top~Option k,
                                   ok t1 lo hi top, ok t2 lo hi top
    ensures ok (tree_union f t1 t2) lo hi top
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x d1 r1 _ hx ->
                match t2
                    Branch l2 y d2 r2 _ hy ->
                        have ok_bare t1 lo hi top
                        have ok_bare t2 lo hi top
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            have union_ok f l1 c.lo lo (Some x) (Some x)
                            have union_ok f r1 c.hi (Some x) hi (Some x)
                            have tree_union f t1 t2 == node (tree_union f l1 c.lo) x (merge f x d1 c.found) (tree_union f r1 c.hi) hx
                            have node_ok (tree_union f l1 c.lo) x (merge f x d1 c.found) (tree_union f r1 c.hi) lo hi top
                        else
                            let c = cut y t1
                            have split_le y t1
                            if x == y
                                have union_ok f c.lo l2 lo (Some y) (Some y)
                                have union_ok f c.hi r2 (Some y) hi (Some y)
                                have tree_union f t1 t2 == node (tree_union f c.lo l2) y (merge_right f y c.found d2) (tree_union f c.hi r2) hy
                                have node_ok (tree_union f c.lo l2) y (merge_right f y c.found d2) (tree_union f c.hi r2) lo hi top
                            else
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have union_ok f c.lo l2 lo (Some y) (Some y)
                                have union_ok f c.hi r2 (Some y) hi (Some y)
                                have tree_union f t1 t2 == node (tree_union f c.lo l2) y (merge_right f y c.found d2) (tree_union f c.hi r2) hy
                                have node_ok (tree_union f c.lo l2) y (merge_right f y c.found d2) (tree_union f c.hi r2) lo hi top
                    _                      -> auto
            _                      -> auto

# The value of a union at a key, from the trees' values there.
fn union_value f w a b -> r : f~(k -> v -> v -> v), w~k, a~Option v, b~Option v, r~Option v
    match a
        Some d ->
            match b
                Some e -> Some (f w d e)
                None   -> Some d
        None   -> b

# A union holds the values of either, `f`'s where both have a key.
lemma union_get w f t1 t2 lo hi top : Ord k, Hash k, w~k, f~(k -> v -> v -> v), t1~Node k v, t2~Node k v, lo~Option k, hi~Option k, top~Option k,
                                      ok t1 lo hi top, ok t2 lo hi top
    ensures value w (tree_union f t1 t2) == union_value f w (value w t1) (value w t2)
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x d1 r1 _ hx ->
                match t2
                    Branch l2 y d2 r2 _ hy ->
                        have node_same t1 lo hi top
                        have node_same t2 lo hi top
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            let a = tree_union f l1 c.lo
                            let b = tree_union f r1 c.hi
                            let o = Some (merge f x d1 c.found)
                            have union_ok f l1 c.lo lo (Some x) (Some x)
                            have union_ok f r1 c.hi (Some x) hi (Some x)
                            have union_get w f l1 c.lo lo (Some x) (Some x)
                            have union_get w f r1 c.hi (Some x) hi (Some x)
                            have tree_union f t1 t2 == pick a x o b
                            have pick_get w a x o b lo hi top
                            have value_split w t1 lo hi top
                            have cut_split w x t2 lo hi (Some x)
                            have merge_value f x d1 c.found
                            let v = value w (tree_union f t1 t2)
                            have union_three f w x v (value w t1) (value w t2) o (Some d1) c.found (value w l1) (value w c.lo) (value w r1) (value w c.hi) (value w a) (value w b)
                        else
                            let c = cut y t1
                            have split_le y t1
                            let a = tree_union f c.lo l2
                            let b = tree_union f c.hi r2
                            let o = Some (merge_right f y c.found d2)
                            have value_split w t2 lo hi top
                            have merge_right_value f y c.found d2
                            if x == y
                                have refl y
                                have cut y t1 == Cut l1 (Some d1) r1
                                have value_split w t1 lo hi top
                                have union_ok f l1 l2 lo (Some y) (Some y)
                                have union_ok f r1 r2 (Some y) hi (Some y)
                                have union_get w f l1 l2 lo (Some y) (Some y)
                                have union_get w f r1 r2 (Some y) hi (Some y)
                                have tree_union f t1 t2 == pick a y o b
                                have pick_get w a y o b lo hi top
                                let v = value w (tree_union f t1 t2)
                                have union_three f w y v (value w t1) (value w t2) o c.found (Some d2) (value w l1) (value w l2) (value w r1) (value w r2) (value w a) (value w b)
                            else
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have cut_split w y t1 lo hi (Some y)
                                have union_ok f c.lo l2 lo (Some y) (Some y)
                                have union_ok f c.hi r2 (Some y) hi (Some y)
                                have union_get w f c.lo l2 lo (Some y) (Some y)
                                have union_get w f c.hi r2 (Some y) hi (Some y)
                                have tree_union f t1 t2 == pick a y o b
                                have pick_get w a y o b lo hi top
                                let v = value w (tree_union f t1 t2)
                                have union_three f w y v (value w t1) (value w t2) o c.found (Some d2) (value w c.lo) (value w l2) (value w c.hi) (value w r2) (value w a) (value w b)
                    _                      -> auto
            _                      -> auto

# A union's value at a key the first tree has: `merge`'s.
lemma merge_value f x d o : f~(k -> v -> v -> v), x~k, d~v, o~Option v
    ensures Some (merge f x d o) == union_value f x (Some d) o
    proof
        auto

# A union's value at a key the second tree has: `merge_right`'s.
lemma merge_right_value f x o e : f~(k -> v -> v -> v), x~k, o~Option v, e~v
    ensures Some (merge_right f x o e) == union_value f x o (Some e)
    proof
        auto

# A union's value at `w`, from the values on either side of a key `x`, and
# at `x`, of the result and of each tree.
lemma union_three f w x p v1 v2 o o1 o2 a1 a2 b1 b2 pa pb : Ord k, f~(k -> v -> v -> v), w~k, x~k, p~Option v, v1~Option v, v2~Option v,
                                                            o~Option v, o1~Option v, o2~Option v, a1~Option v, a2~Option v, b1~Option v,
                                                            b2~Option v, pa~Option v, pb~Option v, o == union_value f x o1 o2,
                                                            p == (if w == x then o else if lt w x then pa else pb),
                                                            pa == union_value f w a1 a2, pb == union_value f w b1 b2,
                                                            v1 == (if w == x then o1 else if lt w x then a1 else b1),
                                                            v2 == (if w == x then o2 else if lt w x then a2 else b2)
    ensures p == union_value f w v1 v2
    proof
        auto

# The treap of the keys of both: as `tree_union`, keeping the root only
# where the other tree has it.
fn tree_inter f t1 t2 -> m : Ord k, Hash k, f~(k -> v -> wv -> uv), t1~Node k v, t2~Node k wv, m~Node k uv
    decreasing count t1 + count t2
    match t1
        Branch l1 x d1 r1 _ hx ->
            match t2
                Branch l2 y d2 r2 _ hy ->
                    if prio_lt hy y hx x
                        let c = cut x t2
                        have split_le x t2
                        let a = tree_inter f l1 c.lo
                        let b = tree_inter f r1 c.hi
                        match c.found
                            Some e -> node a x (f x d1 e) b hx
                            None   -> join a b
                    else
                        let c = cut y t1
                        have split_le y t1
                        let a = tree_inter f c.lo l2
                        let b = tree_inter f c.hi r2
                        match c.found
                            Some e -> node a y (f y e d2) b hy
                            None   -> join a b
                _                      -> Leaf
        _                      -> Leaf

# An intersection of treaps is a treap.
lemma inter_ok f t1 t2 lo hi top : Ord k, Hash k, f~(k -> v -> wv -> uv), t1~Node k v, t2~Node k wv, lo~Option k, hi~Option k, top~Option k,
                                   ok t1 lo hi top, ok t2 lo hi top
    ensures ok (tree_inter f t1 t2) lo hi top
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x d1 r1 _ hx ->
                match t2
                    Branch l2 y d2 r2 _ hy ->
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            let a = tree_inter f l1 c.lo
                            let b = tree_inter f r1 c.hi
                            have inter_ok f l1 c.lo lo (Some x) (Some x)
                            have inter_ok f r1 c.hi (Some x) hi (Some x)
                            match c.found
                                Some e ->
                                    have tree_inter f t1 t2 == node a x (f x d1 e) b hx
                                    have node_ok a x (f x d1 e) b lo hi top
                                None   ->
                                    have tree_inter f t1 t2 == join a b
                                    have join_ok a b x lo hi (Some x)
                                    have raise (join a b) lo hi x top
                        else
                            let c = cut y t1
                            have split_le y t1
                            let a = tree_inter f c.lo l2
                            let b = tree_inter f c.hi r2
                            have cmp x y
                            if x == y
                                have inter_ok f c.lo l2 lo (Some y) (Some y)
                                have inter_ok f c.hi r2 (Some y) hi (Some y)
                                have tree_inter f t1 t2 == node a y (f y d1 d2) b hy
                                have node_ok a y (f y d1 d2) b lo hi top
                            else
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have inter_ok f c.lo l2 lo (Some y) (Some y)
                                have inter_ok f c.hi r2 (Some y) hi (Some y)
                                match c.found
                                    Some e ->
                                        have tree_inter f t1 t2 == node a y (f y e d2) b hy
                                        have node_ok a y (f y e d2) b lo hi top
                                    None   ->
                                        have tree_inter f t1 t2 == join a b
                                        have join_ok a b y lo hi (Some y)
                                        have raise (join a b) lo hi y top
                    _                      -> auto
            _                      -> auto

# The value of an intersection at a key, from the trees' values there.
fn inter_value f w a b -> r : f~(k -> v -> wv -> uv), w~k, a~Option v, b~Option wv, r~Option uv
    match a
        Some d ->
            match b
                Some e -> Some (f w d e)
                None   -> None
        None   -> None

# An intersection holds `f`'s values at the keys of both.
lemma inter_get w f t1 t2 lo hi top : Ord k, Hash k, w~k, f~(k -> v -> wv -> uv), t1~Node k v, t2~Node k wv, lo~Option k, hi~Option k, top~Option k,
                                      ok t1 lo hi top, ok t2 lo hi top
    ensures value w (tree_inter f t1 t2) == inter_value f w (value w t1) (value w t2)
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x d1 r1 _ hx ->
                match t2
                    Branch l2 y d2 r2 _ hy ->
                        have node_same t1 lo hi top
                        have node_same t2 lo hi top
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            let a = tree_inter f l1 c.lo
                            let b = tree_inter f r1 c.hi
                            have inter_ok f l1 c.lo lo (Some x) (Some x)
                            have inter_ok f r1 c.hi (Some x) hi (Some x)
                            have inter_get w f l1 c.lo lo (Some x) (Some x)
                            have inter_get w f r1 c.hi (Some x) hi (Some x)
                            have tree_inter f t1 t2 == pick a x (inter_value f x (Some d1) c.found) b
                            have pick_get w a x (inter_value f x (Some d1) c.found) b lo hi top
                            have value_split w t1 lo hi top
                            have cut_split w x t2 lo hi (Some x)
                            let v = value w (tree_inter f t1 t2)
                            have inter_three f w x v (value w t1) (value w t2) (Some d1) c.found (value w l1) (value w c.lo) (value w r1) (value w c.hi) (value w a) (value w b)
                        else
                            let c = cut y t1
                            have split_le y t1
                            let a = tree_inter f c.lo l2
                            let b = tree_inter f c.hi r2
                            have value_split w t2 lo hi top
                            if x == y
                                have refl y
                                have cut y t1 == Cut l1 (Some d1) r1
                                have value_split w t1 lo hi top
                                have inter_ok f l1 l2 lo (Some y) (Some y)
                                have inter_ok f r1 r2 (Some y) hi (Some y)
                                have inter_get w f l1 l2 lo (Some y) (Some y)
                                have inter_get w f r1 r2 (Some y) hi (Some y)
                                have tree_inter f t1 t2 == pick a y (inter_value f y c.found (Some d2)) b
                                have pick_get w a y (inter_value f y c.found (Some d2)) b lo hi top
                                let v = value w (tree_inter f t1 t2)
                                have inter_three f w y v (value w t1) (value w t2) c.found (Some d2) (value w l1) (value w l2) (value w r1) (value w r2) (value w a) (value w b)
                            else
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have cut_split w y t1 lo hi (Some y)
                                have inter_ok f c.lo l2 lo (Some y) (Some y)
                                have inter_ok f c.hi r2 (Some y) hi (Some y)
                                have inter_get w f c.lo l2 lo (Some y) (Some y)
                                have inter_get w f c.hi r2 (Some y) hi (Some y)
                                have tree_inter f t1 t2 == pick a y (inter_value f y c.found (Some d2)) b
                                have pick_get w a y (inter_value f y c.found (Some d2)) b lo hi top
                                let v = value w (tree_inter f t1 t2)
                                have inter_three f w y v (value w t1) (value w t2) c.found (Some d2) (value w c.lo) (value w l2) (value w c.hi) (value w r2) (value w a) (value w b)
                    _                      -> auto
            _                      -> auto

# An intersection's value at `w`, from the values on either side of a key
# `x`, and at `x`, of the result and of each tree.
lemma inter_three f w x p v1 v2 o1 o2 a1 a2 b1 b2 pa pb : Ord k, f~(k -> v -> wv -> uv), w~k, x~k, p~Option uv, v1~Option v, v2~Option wv,
                                                          o1~Option v, o2~Option wv, a1~Option v, a2~Option wv, b1~Option v, b2~Option wv,
                                                          pa~Option uv, pb~Option uv,
                                                          p == (if w == x then inter_value f x o1 o2 else if lt w x then pa else pb),
                                                          pa == inter_value f w a1 a2, pb == inter_value f w b1 b2,
                                                          v1 == (if w == x then o1 else if lt w x then a1 else b1),
                                                          v2 == (if w == x then o2 else if lt w x then a2 else b2)
    ensures p == inter_value f w v1 v2
    proof
        auto

# The treap of the keys of `t1` not in `t2`, the same way.
fn tree_diff t1 t2 -> m : Ord k, Hash k, t1~Node k v, t2~Node k wv, m~Node k v
    decreasing count t1 + count t2
    match t1
        Branch l1 x d1 r1 _ hx ->
            match t2
                Branch l2 y _ r2 _ hy ->
                    if prio_lt hy y hx x
                        let c = cut x t2
                        have split_le x t2
                        let a = tree_diff l1 c.lo
                        let b = tree_diff r1 c.hi
                        match c.found
                            Some _ -> join a b
                            None   -> node a x d1 b hx
                    else
                        let c = cut y t1
                        have split_le y t1
                        let a = tree_diff c.lo l2
                        let b = tree_diff c.hi r2
                        join a b
                _                     -> t1
        _                      -> Leaf

# A difference of treaps is a treap.
lemma diff_ok t1 t2 lo hi top : Ord k, Hash k, t1~Node k v, t2~Node k wv, lo~Option k, hi~Option k, top~Option k,
                                ok t1 lo hi top, ok t2 lo hi top
    ensures ok (tree_diff t1 t2) lo hi top
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x d1 r1 _ hx ->
                match t2
                    Branch l2 y _ r2 _ hy ->
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            let a = tree_diff l1 c.lo
                            let b = tree_diff r1 c.hi
                            have diff_ok l1 c.lo lo (Some x) (Some x)
                            have diff_ok r1 c.hi (Some x) hi (Some x)
                            match c.found
                                Some _ ->
                                    have tree_diff t1 t2 == join a b
                                    have join_ok a b x lo hi (Some x)
                                    have raise (join a b) lo hi x top
                                None   ->
                                    have tree_diff t1 t2 == node a x d1 b hx
                                    have node_ok a x d1 b lo hi top
                        else
                            let c = cut y t1
                            have split_le y t1
                            have ok_bare t1 lo hi top
                            let a = tree_diff c.lo l2
                            let b = tree_diff c.hi r2
                            have tree_diff t1 t2 == join a b
                            have cmp x y
                            if x == y
                                have diff_ok c.lo l2 lo (Some y) (Some y)
                                have diff_ok c.hi r2 (Some y) hi (Some y)
                                have join_ok a b y lo hi (Some y)
                                have raise (join a b) lo hi y top
                            else
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have diff_ok c.lo l2 lo (Some y) (Some y)
                                have diff_ok c.hi r2 (Some y) hi (Some y)
                                have join_ok a b y lo hi (Some y)
                                have raise (join a b) lo hi y top
                    _                     -> auto
            _                      -> auto

# A difference holds the values of the first at the keys not in the second.
lemma diff_get w t1 t2 lo hi top : Ord k, Hash k, w~k, t1~Node k v, t2~Node k wv, lo~Option k, hi~Option k, top~Option k,
                                   ok t1 lo hi top, ok t2 lo hi top
    ensures value w (tree_diff t1 t2) == if has_key w t2 then None else value w t1
    proof
        decreasing count t1 + count t2
        match t1
            Branch l1 x d1 r1 _ hx ->
                match t2
                    Branch l2 y d2 r2 _ hy ->
                        have node_same t1 lo hi top
                        have node_same t2 lo hi top
                        if below y x
                            let c = cut x t2
                            have split_le x t2
                            have retop t2 lo hi top (Some x)
                            have split_ok x t2 lo hi (Some x)
                            let a = tree_diff l1 c.lo
                            let b = tree_diff r1 c.hi
                            let o = absent c.found d1
                            have diff_ok l1 c.lo lo (Some x) (Some x)
                            have diff_ok r1 c.hi (Some x) hi (Some x)
                            have diff_get w l1 c.lo lo (Some x) (Some x)
                            have diff_get w r1 c.hi (Some x) hi (Some x)
                            have tree_diff t1 t2 == pick a x o b
                            have pick_get w a x o b lo hi top
                            have value_split w t1 lo hi top
                            have cut_has w x t2 lo hi (Some x)
                            have absent_cut d1 x t2 lo hi (Some x)
                            let v = value w (tree_diff t1 t2)
                            have diff_three w x v (value w t1) (has_key w t2) o (Some d1) (has_key x t2) (value w l1) (has_key w c.lo) (value w r1) (has_key w c.hi) (value w a) (value w b)
                        else
                            let c = cut y t1
                            have split_le y t1
                            let a = tree_diff c.lo l2
                            let b = tree_diff c.hi r2
                            have has_split w t2 lo hi top
                            if x == y
                                have refl y
                                have cut y t1 == Cut l1 (Some d1) r1
                                have value_split w t1 lo hi top
                                have diff_ok l1 l2 lo (Some y) (Some y)
                                have diff_ok r1 r2 (Some y) hi (Some y)
                                have diff_get w l1 l2 lo (Some y) (Some y)
                                have diff_get w r1 r2 (Some y) hi (Some y)
                                have tree_diff t1 t2 == pick a y None b
                                have pick_get w a y None b lo hi top
                                let v = value w (tree_diff t1 t2)
                                have diff_three w y v (value w t1) (has_key w t2) None c.found True (value w l1) (has_key w l2) (value w r1) (has_key w r2) (value w a) (value w b)
                            else
                                have below_total x y
                                have retop t1 lo hi top (Some y)
                                have split_ok y t1 lo hi (Some y)
                                have cut_split w y t1 lo hi (Some y)
                                have diff_ok c.lo l2 lo (Some y) (Some y)
                                have diff_ok c.hi r2 (Some y) hi (Some y)
                                have diff_get w c.lo l2 lo (Some y) (Some y)
                                have diff_get w c.hi r2 (Some y) hi (Some y)
                                have tree_diff t1 t2 == pick a y None b
                                have pick_get w a y None b lo hi top
                                let v = value w (tree_diff t1 t2)
                                have diff_three w y v (value w t1) (has_key w t2) None c.found True (value w c.lo) (has_key w l2) (value w c.hi) (has_key w r2) (value w a) (value w b)
                    _                      -> auto
            _                      -> auto

# Whether a treap has `w`: whether it is its root's key, or whether its left
# or right subtree has it, by where `w` is from its root's key.
lemma has_split w t lo hi top : Ord k, Hash k, w~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures match t
        Branch l x _ r _ _ -> has_key w t == if w == x then True else if lt w x then has_key w l else has_key w r
        _                  -> True
    proof
        match t
            Branch l x _ r _ _ ->
                have bound_if w l lo (Some x) (Some x)
                have bound_if w r (Some x) hi (Some x)
                have lt_asym w x
            _                  -> auto

# Whether a treap has `w`, from its cut at `p`: whether it has `p`, or
# whether the part before or after `p` has `w`, by where `w` is from `p`.
lemma cut_has w p t lo hi top : Ord k, Hash k, w~k, p~k, t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures has_key w t == if w == p then has_key p t else if lt w p then has_key w (cut p t).lo else has_key w (cut p t).hi
    proof
        have split_has w p t lo hi top
        have cmp w p
        have lt_asym w p

# What a cut found at `p` says of a difference: no value where the tree has
# `p`, else `d`.
lemma absent_cut d p t lo hi top : Ord k, Hash k, d~v, p~k, t~Node k wv, lo~Option k, hi~Option k, top~Option k,
                                   ok t lo hi top, after lo p, before p hi
    ensures absent (cut p t).found d == if has_key p t then None else Some d
    proof
        have split_get p p t lo hi top
        have has_get_node p t

# A difference's value at `w`, from the values of the result and the first
# tree and whether the second has a key, on either side of a key `x`, and
# at `x`.
lemma diff_three w x p v1 h2 o o1 h a1 ha b1 hb pa pb : Ord k, w~k, x~k, p~Option v, v1~Option v, h2~Bool, o~Option v, o1~Option v, h~Bool,
                                                        a1~Option v, ha~Bool, b1~Option v, hb~Bool, pa~Option v, pb~Option v,
                                                        o == (if h then None else o1),
                                                        p == (if w == x then o else if lt w x then pa else pb),
                                                        pa == (if ha then None else a1), pb == (if hb then None else b1),
                                                        v1 == (if w == x then o1 else if lt w x then a1 else b1),
                                                        h2 == (if w == x then h else if lt w x then ha else hb)
    ensures p == if h2 then None else v1
    proof
        auto

# ── Filtering and mapping ─────────────────────────────────────────────────────

# The treap of the keys of `t` whose values satisfy `p`: each side
# filtered, and the root kept or the sides joined.
fn tree_filter p t -> u : Ord k, Hash k, p~(k -> v -> Bool), t~Node k v, u~Node k v
    match t
        Branch l x d r _ hx ->
            let a = tree_filter p l
            let b = tree_filter p r
            if p x d then node a x d b hx else join a b
        _                   -> Leaf

# A filtered treap is a treap.
lemma filter_ok p t lo hi top : Ord k, Hash k, p~(k -> v -> Bool), t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures ok (tree_filter p t) lo hi top
    proof
        match t
            Branch l x d r _ hx ->
                have filter_ok p l lo (Some x) (Some x)
                have filter_ok p r (Some x) hi (Some x)
                if p x d
                    have node_ok (tree_filter p l) x d (tree_filter p r) lo hi top
                else
                    have join_ok (tree_filter p l) (tree_filter p r) x lo hi (Some x)
                    have raise (join (tree_filter p l) (tree_filter p r)) lo hi x top
            _                   -> auto

# The value of a filtered tree at a key.
fn kept p w a -> r : p~(k -> v -> Bool), w~k, a~Option v, r~Option v
    match a
        Some d -> if p w d then a else None
        None   -> None

# A filtered treap holds the values that satisfy `p`.
lemma filter_get w p t lo hi top : Ord k, Hash k, w~k, p~(k -> v -> Bool), t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures value w (tree_filter p t) == kept p w (value w t)
    proof
        match t
            Branch l x d r _ hx ->
                let a = tree_filter p l
                let b = tree_filter p r
                let o = kept p x (Some d)
                have hx == hash x
                have filter_ok p l lo (Some x) (Some x)
                have filter_ok p r (Some x) hi (Some x)
                have filter_get w p l lo (Some x) (Some x)
                have filter_get w p r (Some x) hi (Some x)
                have tree_filter p t == pick a x o b
                have pick_get w a x o b lo hi top
                have value_split w t lo hi top
                have filter_three p w x d (value w (tree_filter p t)) (value w t) o (value w l) (value w r) (value w a) (value w b)
            _                   -> auto

# A filtered tree's value at `w`, from the values on either side of a key
# `x`, and at `x`, of the result and of the tree.
lemma filter_three p w x d u t o l r a b : Ord k, p~(k -> v -> Bool), w~k, x~k, d~v, u~Option v, t~Option v, o~Option v, l~Option v,
                                           r~Option v, a~Option v, b~Option v, o == kept p x (Some d),
                                           u == (if w == x then o else if lt w x then a else b), a == kept p w l, b == kept p w r,
                                           t == (if w == x then Some d else if lt w x then l else r)
    ensures u == kept p w t
    proof
        auto

# `t` with `f x d` in place of each value `d`, in the same shape.
fn tree_map f t -> u : f~(k -> v -> wv), t~Node k v, u~Node k wv
    match t
        Branch l x d r n hx -> Branch (tree_map f l) x (f x d) (tree_map f r) n hx
        Step x d r up hx    -> Step x (f x d) (tree_map f r) (tree_map f up) hx
        Leaf                -> Leaf

# Mapping keeps the size.
lemma map_weight f t : f~(k -> v -> wv), t~Node k v
    ensures weight (tree_map f t) == weight t
    proof
        auto

# A mapped treap is a treap.
lemma map_ok f t lo hi top : Ord k, Hash k, f~(k -> v -> wv), t~Node k v, lo~Option k, hi~Option k, top~Option k, ok t lo hi top
    ensures ok (tree_map f t) lo hi top
    proof
        match t
            Branch l x d r _ hx ->
                have map_ok f l lo (Some x) (Some x)
                have map_ok f r (Some x) hi (Some x)
                have map_weight f l
                have map_weight f r
            _                   -> auto

# The value of a mapped tree at a key.
fn mapped f w a -> r : f~(k -> v -> wv), w~k, a~Option v, r~Option wv
    match a
        Some d -> Some (f w d)
        None   -> None

# A mapped tree holds `f`'s values.
lemma map_get w f t : f~(k -> v -> wv), w~k, t~Node k v
    ensures value w (tree_map f t) == mapped f w (value w t)
    proof
        match t
            Branch l x d r _ hx ->
                have map_get w f l
                have map_get w f r
            Step x d r up hx    ->
                have map_get w f r
                have map_get w f up
            Leaf                -> auto

# ── Order of keys ─────────────────────────────────────────────────────────────

# The largest key of a path's tree, with its value: up to the root, then
# right.
fn peak z -> r : z~Node k v, r~Option (k, v)
    match z
        Step x d r up _ ->
            match up
                Step _ _ _ _ _ -> peak up
                _              -> Some (rightmost x d r)
        _               -> None

# The last key of `x` followed by the tree `t`, with its value.
fn rightmost x d t -> r : x~k, d~v, t~Node k v, r~(k, v)
    match t
        Branch _ y e r _ _ -> rightmost y e r
        _                  -> (x, d)

# The largest key of a path's tree is in the path, with its value, and
# every key of the tree is before or with it.
lemma peak_get w z t : Ord k, Hash k, w~k, z~Node k v, t~Node k v, path z, ok (close z t) None None None
    ensures match peak z
        Some (m, d) -> value m z == Some d and (has_key w (close z t) implies le w m)
        None        -> first_key z == None
    proof
        match z
            Step x d r up hx ->
                have close_focus up (node t x d r hx)
                match up
                    Step _ _ _ _ _ ->
                        have peak_get w up (node t x d r hx)
                        match peak up
                            Some (m, e) ->
                                have above_path m up (node t x d r hx)
                                have has_get_node m up
                                have value_out m r (Some x) (first_key up) (Some x)
                                match up
                                    Step y _ _ _ _ ->
                                        have node_parts t x d r hx None (first_key up) (first_key up)
                                        have peak_three m x y d e (value m z) (value m r) (value m up)
                                    _              -> auto
                            None        -> auto
                    _              ->
                        have close_focus z t
                        have rightmost_max w x d r (Some x)
                        have rightmost_max x x d r (Some x)
                        have bound_if w t None (Some x) (Some x)
                        have cmp w x
                        have le_trans_if w x (key_of (rightmost x d r))
                        have lt_asym x (key_of (rightmost x d r))
                        have has_close w z t
            Leaf             -> auto
            _                -> auto

# A path's largest key `m` is past its first step `x`, so the path's value
# there, `z`, is that of the rest of the path, `u`, not of `x` or of its
# right subtree, `r`, whose keys come before the rest's first, `y`.
lemma peak_three m x y d e z r u : Ord k, m~k, x~k, y~k, d~v, e~v, z~Option v, r~Option v, u~Option v, lt x y, le y m,
                                   z == (if m == x then Some d else either r u), not (lt m y) implies r == None, u == Some e
    ensures z == Some e
    proof
        have lt_asym m y

# The key of a pair.
fn key_of p -> x : p~(k, v), x~k
    match p
        (y, _) -> y

# `rightmost x d t` is `x` with `d`, or a key of `t` with its value there;
# `x` and the keys of `t` are before or with it, for `t` a treap after `x`.
lemma rightmost_max w x d t top : Ord k, Hash k, w~k, x~k, d~v, t~Node k v, top~Option k, ok t (Some x) None top
    ensures match rightmost x d t
        (m, e) -> ((m == x and e == d) or (lt x m and value m t == Some e)) and ((w == x or has_key w t) implies le w m)
    proof
        match t
            Branch l y e r _ hy ->
                have rightmost x d t == rightmost y e r
                have rightmost_max w y e r (Some y)
                have rightmost_max y y e r (Some y)
                have bound_if w l (Some x) (Some y) (Some y)
                match rightmost y e r
                    (m, o) ->
                        have value_split m t (Some x) None top
                        have right_three w x y m d e o (value m t) (value m l) (value m r) (has_key w t) (has_key w l) (has_key w r)
            Leaf                -> have refl x
            _                   -> auto

# The largest key `m` of a node after `x`, with its value `o`, from its
# right subtree's: `t`, `l` and `r` are the values at `m` of the node and
# its subtrees, `h`, `hl` and `hr` whether they have `w`.
lemma right_three w x y m d e o t l r h hl hr : Ord k, w~k, x~k, y~k, m~k, d~v, e~v, o~v, t~Option v, l~Option v, r~Option v, h~Bool,
                                                hl~Bool, hr~Bool, lt x y,
                                                ((m == y and o == e) or (lt y m and r == Some o)) and ((w == y or hr) implies le w m),
                                                le y m, hl implies lt w y,
                                                t == (if m == y then Some e else if lt m y then l else r), h == (w == y or hl or hr)
    ensures ((m == x and o == d) or (lt x m and t == Some o)) and ((w == x or h) implies le w m)
    proof
        have refl y
        have le_trans_if y m x
        have cmp x m
        have cmp w y
        have le_trans_if w y m
        have lt_asym x y
        have lt_asym m y

# ── Building from a list ──────────────────────────────────────────────────────

# Whether the keys of `ps` are in increasing order, each after `lo` and
# after the one before it.
fn chain lo ps -> r : Ord k, lo~Option k, ps~List (k, v), r~Bool
    match ps
        (x, _) :: rest -> after lo x and chain (Some x) rest
        []             -> True

# The first key of a list, if any.
fn head_key ps -> r : ps~List (k, v), r~Option k
    match ps
        (x, _) :: _ -> Some x
        []          -> None

# A list in increasing order after `m` is after anything `m` is after.
lemma chain_from lo m ps : Ord k, lo~Option k, m~k, ps~List (k, v), chain (Some m) ps, after lo m
    ensures chain lo ps
    proof
        match ps
            (x, _) :: _ -> have after_trans lo m x
            []          -> auto

# The value of the last pair of `ps` with the key `w`.
fn last_value w ps -> r : Eq k, w~k, ps~List (k, v), r~Option v
    match ps
        (x, d) :: rest -> either (last_value w rest) (if x == w then Some d else None)
        []             -> None

# The last value for a key is the first in the reversed list.
lemma last_lookup w ps : Eq k, w~k, ps~List (k, v)
    ensures last_value w ps == list.lookup w (list.reverse ps)
    proof
        match ps
            p :: rest ->
                have last_lookup w rest
                have list.lookup_reverse_cons w p rest
            []        -> auto

# The last value for a key, of a pair and the pairs after it.
lemma last_cons w x d rest : Eq k, w~k, x~k, d~v, rest~List (k, v)
    ensures last_value w ((x, d) :: rest) == either (last_value w rest) (if x == w then Some d else None)
    proof
        auto

# A list in increasing order after `lo` has no key up to `lo`.
lemma chain_out w lo ps : Ord k, w~k, lo~Option k, ps~List (k, v), chain lo ps
    ensures not (after lo w) implies last_value w ps == None
    proof
        match ps
            (x, _) :: rest ->
                have chain_out w (Some x) rest
                have lt_asym w x
                match lo
                    Some b ->
                        have lt_trans_if b x w
                        have cmp w b
                        have cmp w x
                    None   -> auto
            []             -> auto

# A tree of the first pairs of a list, and the rest of the list.
record Built k v
    tree~Node k v
    rest~List (k, v)

# A tree of the first `n` pairs of `ps`, in increasing order of keys: the
# halves built on either side of the middle one, joined, and the middle
# one put in. Each step takes time proportional to the trees' depth, so the
# whole takes time linear in `n`.
fn build n ps -> b : Ord k, Hash k, n~Nat, ps~List (k, v), n <= Seq.len ps, b~Built k v,
                     Seq.len b.rest + n == Seq.len ps
    decreasing n
    if n == 0
        Built Leaf ps
    else
        let k = n / 2
        let l = build k ps
        match l.rest
            (x, d) :: more ->
                let r = build (n - k - 1) more
                Built (ins x d (hash x) (join l.tree r.tree)) r.rest
            []             -> Built Leaf []

# Built from a list in increasing order, a treap of its first pairs, below
# the next one.
lemma build_ok n ps lo : Ord k, Hash k, n~Nat, ps~List (k, v), lo~Option k, n <= Seq.len ps, chain lo ps
    ensures ok (build n ps).tree lo (head_key (build n ps).rest) None and chain lo (build n ps).rest
    proof
        decreasing n
        if n == 0
            auto
        else
            let k = n / 2
            let l = build k ps
            have build_ok k ps lo
            match l.rest
                (x, d) :: more ->
                    let r = build (n - k - 1) more
                    have build n ps == Built (ins x d (hash x) (join l.tree r.tree)) r.rest
                    have build_ok (n - k - 1) more (Some x)
                    have chain_from lo x r.rest
                    have join_ok l.tree r.tree x lo (head_key r.rest) None
                    have ins_ok x d (join l.tree r.tree) lo (head_key r.rest) None
                []             -> auto

# The first pairs' values are in the tree, the others' in the rest.
lemma build_get w n ps lo : Ord k, Hash k, w~k, n~Nat, ps~List (k, v), lo~Option k, n <= Seq.len ps, chain lo ps
    ensures last_value w ps == either (last_value w (build n ps).rest) (value w (build n ps).tree)
    proof
        decreasing n
        if n == 0
            auto
        else
            let k = n / 2
            let l = build k ps
            have build_ok k ps lo
            have build_get w k ps lo
            match l.rest
                (x, d) :: more ->
                    let r = build (n - k - 1) more
                    have build n ps == Built (ins x d (hash x) (join l.tree r.tree)) r.rest
                    have build_ok (n - k - 1) more (Some x)
                    have build_get w (n - k - 1) more (Some x)
                    have chain_from lo x r.rest
                    have chain_out w (Some x) more
                    have chain_out w (Some x) r.rest
                    have value_out w l.tree lo (Some x) None
                    have value_out w r.tree (Some x) (head_key r.rest) None
                    have join_ok l.tree r.tree x lo (head_key r.rest) None
                    have join_get w l.tree r.tree x lo (head_key r.rest) None
                    have ins_get w x d (join l.tree r.tree) lo (head_key r.rest) None
                    have last_cons w x d more
                    let t = value w (build n ps).tree
                    have build_three w x d (last_value w ps) (last_value w ((x, d) :: more)) (last_value w more) (last_value w r.rest) (value w l.tree) (value w r.tree) t (value w (join l.tree r.tree))
                []             -> auto

# A tree built around the pair `(x, d)` has the list's last value at `w`:
# `g` is the list's, `p` that of the pairs from `x` on, `m` and `q` those
# of the pairs after `x` and after the right half, `a` and `b` the values
# of the halves' trees, `t` and `j` those of the tree and the halves'
# join.
lemma build_three w x d g p m q a b t j : Ord k, w~k, x~k, d~v, g~Option v, p~Option v, m~Option v, q~Option v, a~Option v, b~Option v,
                                          t~Option v, j~Option v, g == either p a, p == either m (if x == w then Some d else None),
                                          m == either q b, t == (if w == x then Some d else j), j == either a b,
                                          not (lt w x) implies a == None, not (lt x w) implies m == None and q == None and b == None
    ensures g == either q t
    proof
        have cmp w x
        have lt_asym w x

# Built from a list in increasing order, a treap of as many keys as pairs
# taken.
lemma build_count n ps lo : Ord k, Hash k, n~Nat, ps~List (k, v), lo~Option k, n <= Seq.len ps, chain lo ps
    ensures count (build n ps).tree <= n
    proof
        decreasing n
        if n == 0
            auto
        else
            let k = n / 2
            let l = build k ps
            have build_ok k ps lo
            have build_count k ps lo
            match l.rest
                (x, d) :: more ->
                    let r = build (n - k - 1) more
                    have build n ps == Built (ins x d (hash x) (join l.tree r.tree)) r.rest
                    have build_ok (n - k - 1) more (Some x)
                    have build_count (n - k - 1) more (Some x)
                    have join_ok l.tree r.tree x lo (head_key r.rest) None
                    have ok_bare l.tree lo (Some x) None
                    have ok_bare r.tree (Some x) (head_key r.rest) None
                    have join_has x l.tree r.tree
                    have ins_count x d (join l.tree r.tree) lo (head_key r.rest) None
                    have one_more (count (ins x d (hash x) (join l.tree r.tree))) (count (join l.tree r.tree)) (has_key x (join l.tree r.tree))
                    have count (join l.tree r.tree) == count l.tree + count r.tree
                []             -> auto

# A count that grows by one where a key wasn't there grows by at most one.
lemma one_more n c h : n~Nat, c~Nat, h~Bool, n == (if h then c else c + 1)
    ensures n <= c + 1
    proof
        auto

# Built from a whole list in increasing order, a treap, and nothing left.
lemma build_all ps : Ord k, Hash k, ps~List (k, v), chain None ps
    ensures ok (build (Seq.len ps) ps).tree None None None and (build (Seq.len ps) ps).rest == []
    proof
        have build_ok (Seq.len ps) ps None
        match (build (Seq.len ps) ps).rest
            []     -> auto
            _ :: _ -> auto

# `ps` without a pair whose key is that of the pair after it.
fn dedupe ps -> qs : Ord k, ps~List (k, v), qs~List (k, v), Seq.len qs <= Seq.len ps
    match ps
        (x, d) :: rest ->
            match rest
                (y, _) :: _ -> if le x y and le y x then dedupe rest else (x, d) :: dedupe rest
                []          -> [(x, d)]
        []             -> []

# A list's last value for a key is there when the list has the key first.
lemma last_head w x d rest : Eq k, w~k, x~k, d~v, rest~List (k, v)
    ensures (last_value w ((x, d) :: rest) != None) == (x == w or last_value w rest != None)
    proof
        auto

# Dropping a pair before one of the same key keeps the last values.
lemma dedupe_last w ps : Ord k, w~k, ps~List (k, v)
    ensures last_value w (dedupe ps) == last_value w ps
    proof
        match ps
            (x, d) :: rest ->
                have dedupe_last w rest
                match rest
                    (y, e) :: more ->
                        have cmp x y
                        have last_head w y e more
                    []             -> auto
            []             -> auto

# `t` with the pairs of `ps` put in, in order.
fn insert_all ps t -> r : Ord k, Hash k, ps~List (k, v), t~Tree k v, r~Tree k v
    match ps
        (x, d) :: rest -> insert_all rest (insert x d t)
        []             -> t

# `insert_all ps t` has at most `len ps` keys more than `t`.
lemma len_insert_all ps t : Ord k, Hash k, ps~List (k, v), t~Tree k v
    ensures len (insert_all ps t) <= len t + Seq.len ps
    proof
        match ps
            (x, d) :: rest ->
                let u = insert x d t
                have insert_all ps t == insert_all rest u
                have Seq.len ps == Seq.len rest + 1
                have len_insert_all rest u
                have len_insert x d t
                have len_more (len (insert_all ps t)) (len u) (len t) (Seq.len rest) (Seq.len ps) (has x t)
            []             -> auto

# Putting in a pair and then `r` more, `p` keys from `t`, `l` after the
# first: at most `t` and the `s` pairs.
lemma len_more p l t r s h : p~Nat, l~Nat, t~Nat, r~Nat, s~Nat, h~Bool, p <= l + r, l == (if h then t else t + 1), s == r + 1
    ensures p <= t + s
    proof
        auto

# `insert_all ps t` has the last value `ps` gives each key, and `t`'s at
# the others.
lemma insert_all_get w ps t : Ord k, Hash k, w~k, ps~List (k, v), t~Tree k v
    ensures get w (insert_all ps t) == either (last_value w ps) (get w t)
    proof
        match ps
            (x, d) :: rest ->
                have insert_all ps t == insert_all rest (insert x d t)
                have insert_all_get w rest (insert x d t)
                have get_insert w x d t
                have last_cons w x d rest
                have insert_last w x d (get w (insert_all ps t)) (last_value w rest) (get w (insert x d t)) (get w t) (last_value w ps)
            []             -> auto

# Putting in `(x, d)` and then pairs whose last value at `w` is `l`, at `w`:
# `p` after, `g` and `h` before and after putting in `(x, d)`, `q` the last
# value of the pairs from `(x, d)` on.
lemma insert_last w x d p l h g q : Eq k, w~k, x~k, d~v, p~Option v, l~Option v, h~Option v, g~Option v, q~Option v,
                                    p == either l h, h == (if w == x then Some d else g),
                                    q == either l (if x == w then Some d else None)
    ensures p == either q g
    proof
        auto
