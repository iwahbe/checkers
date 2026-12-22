# map.ck — ordered maps, uniquely represented.
# A map is a treap (`std.collection.treap`) of its keys, each with its value: a search
# tree by `Ord` and a heap by priority, where a key `x`'s priority is
# `(hash x, x)`. Different keys have different priorities, so the keys
# alone decide the tree's shape, and `==`, which compares structure, is map
# equality whatever order the keys were put in. The tree is kept as the
# path from its smallest key up to its root, so `uncons` takes amortized
# constant time. Costs are expected, for keys that don't depend on the hash
# (Seidel and Aragon, *Randomized search trees*, 1996; Blelloch and
# Reid-Miller, *Fast set operations using treaps*, 1998).
module std.collection.map

import std.core (Bool, Eq, Functor, Option, Some, None, Ord, Unit, fmap, size)
import std.seq (Seq, contains)
import std.collection.list (List)
import std.string (String)
import std.hash (Hash)
import std.collection.list
import std.collection.set (Set)
import std.collection.set
import std.string (Debug, debug)
import std.string as string
import std.collection.treap (Tree)
import std.collection.treap

# A map from keys of type `k` to values of type `v`, by increasing key.
# Built only by this module's functions, from trees of its keys and
# values.
export abstract enum Map k +v : Ord k, Hash k
    Map t : t~Tree k v

# Two maps compare with `==`: the same keys, with equal values at each.
instance Eq (Map k v) : Eq v

# Taken apart from the smallest key: its key and value, and the rest.
instance Seq (Map k v)
    type Elem = (k, v)
    type Piece = Map k v
    fn uncons m
        match m
            Map t ->
                match treap.pop t
                    Some (x, d, rest) -> Some ((x, d), Map rest)
                    None              -> None
    # One more than the rest's count, from the tree's.
    lemma len_uncons m
        proof
            match m
                Map t ->
                    match treap.pop t
                        Some (x, d, rest) -> have Seq.uncons m == Some ((x, d), Map rest)
                        None              -> have Seq.uncons m == None
    # The count the tree keeps.
    fn len m
        match m
            Map t -> treap.len t
    # From the count, without walking.
    fn at_least n m
        match m
            Map t -> treap.len t >= n
    # The first `n` keys and the others, both maps: the tree cut by rank,
    # in expected O(log n).
    fn split_at n m
        match m
            Map t ->
                match treap.split_at n t
                    (lo, hi) -> (Map lo, Map hi)

# Shown as `{1: "a", 2: "b"}`, by increasing key.
instance Debug (Map k v)
    fn debug m
        match m
            (x, d) :: rest -> string.concat ("{" :: Debug.debug x :: ": " :: Debug.debug d :: shown rest) ++ "}"
            []             -> "{}"

# Each key of `m` and its value after a comma, as `debug` shows them.
fn shown m -> r : m~Map k v, r~List String
    match m
        (x, d) :: rest -> ", " :: debug x :: ": " :: debug d :: shown rest
        []             -> []

# `g` applied to each value, in the same shape: O(n).
instance Functor (Map k)
    fn fmap g m
        map_with_key (\_ d -> g d) m
    lemma fmap_id m
        proof
            have fmap_same m
            have ext (fmap (\x -> x) m) m
    lemma fmap_comp g h m
        proof
            have fmap_twice g h m
            have ext (fmap (\x -> g (h x)) m) (fmap g (fmap h m))

# The values of a map, by increasing key: a sequence walked as the map
# is, made in constant time.
export abstract enum Values k +v : Ord k, Hash k
    Values t : t~Tree k v

# Taken apart from the value at the smallest key.
instance Seq (Values k v)
    type Elem = v
    type Piece = Values k v
    fn uncons vs
        match vs
            Values t ->
                match treap.pop t
                    Some (_, d, rest) -> Some (d, Values rest)
                    None              -> None
    # One more than the rest's count, from the tree's.
    lemma len_uncons vs
        proof
            match vs
                Values t ->
                    match treap.pop t
                        Some (_, d, rest) -> have Seq.uncons vs == Some (d, Values rest)
                        None              -> have Seq.uncons vs == None
    # The count the tree keeps.
    fn len vs
        match vs
            Values t -> treap.len t
    # From the count, without walking.
    fn at_least n vs
        match vs
            Values t -> treap.len t >= n
    # The first `n` values and the others, cut by rank.
    fn split_at n vs
        match vs
            Values t ->
                match treap.split_at n t
                    (lo, hi) -> (Values lo, Values hi)

# Shown as a list, `["a", "b"]`, by increasing key.
instance Debug (Values k v)
    fn debug vs
        match vs
            d :: rest -> string.concat ("[" :: Debug.debug d :: listed rest) ++ "]"
            []        -> "[]"

# Each value after a comma, as `debug` shows it.
fn listed vs -> r : vs~Values k v, r~List String
    match vs
        d :: rest -> ", " :: debug d :: listed rest
        []        -> []

# ── Maps ──────────────────────────────────────────────────────────────────────

# The tree of a map.
fn tree m -> t : Ord k, Hash k, m~Map k v, t~Tree k v
    match m
        Map t -> t

# The map with no keys.
export fn empty -> m : Ord k, Hash k, m~Map k v
    Map treap.empty

# The map of one key, with its value.
export fn singleton key d -> m : Ord k, Hash k, key~k, d~v, m~Map k v
    Map (treap.singleton key d)

# The value at `key`, if `key` is one of `m`'s.
export fn lookup key m -> r : Ord k, Hash k, key~k, m~Map k v, r~Option v
    treap.get key (tree m)

# Whether `key` is one of `m`'s keys.
export fn has key m -> r : Ord k, Hash k, key~k, m~Map k v, r~Bool
    treap.has key (tree m)

# `m` with `d` at `key`, in place of any value there.
export fn insert key d m -> r : Ord k, Hash k, key~k, d~v, m~Map k v, r~Map k v
    Map (treap.insert key d (tree m))

# `m` without `key`.
export fn remove key m -> r : Ord k, Hash k, key~k, m~Map k v, r~Map k v
    Map (treap.remove key (tree m))

# `m` with the value at `key` given by `f` from the value there, if any:
# put in where `f` gives one, taken out where it gives `None`.
export fn alter key f m -> r : Ord k, Hash k, key~k, f~(Option v -> Option v), m~Map k v, r~Map k v
    match f (lookup key m)
        Some d -> insert key d m
        None   -> remove key m

# The smallest key and its value, if there is one.
export fn min m -> r : m~Map k v, r~Option (k, v)
    treap.first (tree m)

# The largest key and its value, if there is one.
export fn max m -> r : m~Map k v, r~Option (k, v)
    treap.last (tree m)

# The map of the pairs of any sequence, the last value given for a key
# kept: at most as many pairs as it has. One whose keys never decrease
# takes time linear in its length; any other, O(n log n).
export fn from xs -> m : Seq t, Seq.Elem t == (k, v), Ord k, Hash k, xs~t, m~Map k v, Seq.len m <= Seq.len xs
    Map (treap.from (list.from xs))

# The set of `m`'s keys, in the same shape: O(n).
export fn keys m -> s : Ord k, Hash k, m~Map k v, s~Set k
    set.of_tree (treap.map_with_key nothing (tree m))

# `m`'s values, by increasing key, in constant time.
export fn values m -> r : Ord k, Hash k, m~Map k v, r~Values k v
    Values (tree m)

# The keys `x` of `m`, with their values `d`, for which `p x d` holds.
export fn filter p m -> r : Ord k, Hash k, p~(k -> v -> Bool), m~Map k v, r~Map k v
    Map (treap.filter p (tree m))

# `m` with `f x d` in place of each value `d` at a key `x`, in the same
# shape: O(n).
export fn map_with_key f m -> r : Ord k, Hash k, f~(k -> v -> w), m~Map k v, r~Map k w
    Map (treap.map_with_key f (tree m))

# The keys of `m` or `n`, with `m`'s value at a key of both.
export fn union m n -> r : Ord k, Hash k, m~Map k v, n~Map k v, r~Map k v
    Map (treap.union_with first (tree m) (tree n))

# The keys of `m` or `n`, with `f x a b` at a key `x` of both, where `m`
# has `a` and `n` has `b`.
export fn union_with f m n -> r : Ord k, Hash k, f~(k -> v -> v -> v), m~Map k v, n~Map k v, r~Map k v
    Map (treap.union_with f (tree m) (tree n))

# The keys of both `m` and `n`, with `f x a b` at each `x`, where `m` has
# `a` and `n` has `b`.
export fn intersection_with f m n -> r : Ord k, Hash k, f~(k -> v -> w -> u), m~Map k v, n~Map k w, r~Map k u
    Map (treap.inter_with f (tree m) (tree n))

# The keys of `m` not in `n`, with their values in `m`.
export fn difference m n -> r : Ord k, Hash k, m~Map k v, n~Map k w, r~Map k v
    Map (treap.difference (tree m) (tree n))

# The keys of `m` before `key`, the value at `key`, and the keys after it.
export fn split key m -> r : Ord k, Hash k, key~k, m~Map k v, r~(Map k v, Option v, Map k v)
    match treap.split key (tree m)
        (lo, found, hi) -> (Map lo, found, Map hi)

# The keys of `m` from `lo` up to `hi`, `lo` included and `hi` not, for
# `lo` before `hi` or equal to it: `range a b` and `range b c` share no key,
# and together are `range a c`.
export fn range lo hi m -> r : Ord k, Hash k, lo~k, hi~k, m~Map k v, lo <= hi, r~Map k v
    Map (treap.range lo hi (tree m))

# The first of two values: a union's at a key of both.
fn first x a b -> r : x~k, a~v, b~v, r~v
    a

# No value: a set's, for a key.
fn nothing x d -> r : x~k, d~v, r~Unit
    ()

# ── What the functions do ─────────────────────────────────────────────────────

# The empty map has no keys.
export lemma lookup_empty key m : Ord k, Hash k, key~k, m~Map k v, m == empty
    ensures lookup key m == None
    proof
        have treap.get_empty key v

# `singleton k d` has `d` at `k` and nothing else.
export lemma lookup_singleton j key d : Ord k, Hash k, j~k, key~k, d~v
    ensures lookup j (singleton key d) == if j == key then Some d else None
    proof
        have treap.get_singleton j key d

# `insert k d m` has `d` at `k`, and `m`'s value at every other key.
export lemma lookup_insert j key d m : Ord k, Hash k, j~k, key~k, d~v, m~Map k v
    ensures lookup j (insert key d m) == if j == key then Some d else lookup j m
    proof
        have treap.get_insert j key d (tree m)

# `remove k m` has `m`'s value at every key but `k`, and none at `k`.
export lemma lookup_remove j key m : Ord k, Hash k, j~k, key~k, m~Map k v
    ensures lookup j (remove key m) == if j == key then None else lookup j m
    proof
        have treap.get_remove j key (tree m)

# `alter k f m` has `f`'s value at `k`, given `m`'s, and `m`'s value at
# every other key.
export lemma lookup_alter j key f m : Ord k, Hash k, j~k, key~k, f~(Option v -> Option v), m~Map k v
    ensures lookup j (alter key f m) == if j == key then f (lookup key m) else lookup j m
    proof
        match f (lookup key m)
            Some d -> have lookup_insert j key d m
            None   -> have lookup_remove j key m

# A key is one of a map's where the map has a value there.
export lemma has_lookup key m : Ord k, Hash k, key~k, m~Map k v
    ensures has key m == (lookup key m != None)
    proof
        have treap.has_get key (tree m)

# Inserting at a key that isn't there adds one to the count.
export lemma len_insert key d m : Ord k, Hash k, key~k, d~v, m~Map k v
    ensures Seq.len (insert key d m) == if has key m then Seq.len m else Seq.len m + 1
    proof
        have treap.len_insert key d (tree m)

# Removing a key that is there takes one off the count.
export lemma len_remove key m : Ord k, Hash k, key~k, m~Map k v
    ensures Seq.len (remove key m) + (if has key m then 1 else 0) == Seq.len m
    proof
        have treap.len_remove key (tree m)

# A union has the keys of either map, with `m`'s value at a key of both.
export lemma lookup_union j m n : Ord k, Hash k, j~k, m~Map k v, n~Map k v
    ensures lookup j (union m n) == match lookup j m
        Some d -> Some d
        None   -> lookup j n
    proof
        have tree (union m n) == treap.union_with first (tree m) (tree n)
        have treap.get_union_with j first (tree m) (tree n)

# A union has the keys of either map, with `f`'s value at a key of both.
export lemma lookup_union_with j f m n : Ord k, Hash k, j~k, f~(k -> v -> v -> v), m~Map k v, n~Map k v
    ensures lookup j (union_with f m n) == match lookup j m
        Some a ->
            match lookup j n
                Some b -> Some (f j a b)
                None   -> Some a
        None   -> lookup j n
    proof
        have tree (union_with f m n) == treap.union_with f (tree m) (tree n)
        have treap.get_union_with j f (tree m) (tree n)

# An intersection has the keys of both maps, with `f`'s value at each.
export lemma lookup_intersection_with j f m n : Ord k, Hash k, j~k, f~(k -> v -> w -> u), m~Map k v, n~Map k w
    ensures lookup j (intersection_with f m n) == match lookup j m
        Some a ->
            match lookup j n
                Some b -> Some (f j a b)
                None   -> None
        None   -> None
    proof
        have tree (intersection_with f m n) == treap.inter_with f (tree m) (tree n)
        have treap.get_inter_with j f (tree m) (tree n)

# A difference has `m`'s values at the keys not in `n`.
export lemma lookup_difference j m n : Ord k, Hash k, j~k, m~Map k v, n~Map k w
    ensures lookup j (difference m n) == if has j n then None else lookup j m
    proof
        have treap.get_difference j (tree m) (tree n)

# `split k m` has the keys before `k`, the value at `k`, and the keys
# after it.
export lemma lookup_split j key m : Ord k, Hash k, j~k, key~k, m~Map k v
    ensures match split key m
        (lo, found, hi) -> lookup j lo == (if j < key then lookup j m else None) and found == lookup key m and
                           lookup j hi == (if key < j then lookup j m else None)
    proof
        have treap.get_split j key (tree m)

# `range lo hi m` has the keys of `m` from `lo` up to `hi`, not including
# `hi`.
export lemma lookup_range j lo hi m : Ord k, Hash k, j~k, lo~k, hi~k, m~Map k v, lo <= hi
    ensures lookup j (range lo hi m) == if lo <= j and j < hi then lookup j m else None
    proof
        have treap.get_range j lo hi (tree m)

# `fmap g m` has `g a` where `m` has `a`.
export lemma lookup_fmap j g m : Ord k, Hash k, j~k, g~(v -> w), m~Map k v
    ensures lookup j (fmap g m) == match lookup j m
        Some a -> Some (g a)
        None   -> None
    proof
        have treap.get_map j (\_ d -> g d) (tree m)

# `map_with_key f m` has `f x a` where `m` has `a` at `x`.
export lemma lookup_map_with_key j f m : Ord k, Hash k, j~k, f~(k -> v -> w), m~Map k v
    ensures lookup j (map_with_key f m) == match lookup j m
        Some a -> Some (f j a)
        None   -> None
    proof
        have treap.get_map j f (tree m)

# `filter p m` has the keys of `m` whose values satisfy `p`.
export lemma lookup_filter j p m : Ord k, Hash k, j~k, p~(k -> v -> Bool), m~Map k v
    ensures lookup j (filter p m) == match lookup j m
        Some a -> if p j a then Some a else None
        None   -> None
    proof
        have treap.get_filter j p (tree m)

# `from xs` has, at each key, the last value `xs` gives it.
export lemma lookup_from j xs : Seq t, Seq.Elem t == (k, v), Ord k, Hash k, j~k, xs~t
    ensures lookup j (from xs) == list.lookup j (list.reverse (list.from xs))
    proof
        have treap.get_from j (list.from xs)

# The keys of a map are its keys.
export lemma keys_member key m : Ord k, Hash k, key~k, m~Map k v
    ensures set.member key (keys m) == has key m
    proof
        have set.member_of_tree key (treap.map_with_key nothing (tree m))
        have treap.has_get key (treap.map_with_key nothing (tree m))
        have treap.get_map key nothing (tree m)
        have treap.has_get key (tree m)

# `min m` is the smallest key of `m`, with its value; it is `None` only for
# the empty map.
export lemma min_lookup j m : j~k, m~Map k v
    ensures match min m
        None          -> lookup j m == None
        Some (key, d) -> lookup key m == Some d and (has j m implies key <= j)
    proof
        have treap.first_get j (tree m)

# `max m` is the largest key of `m`, with its value; it is `None` only for
# the empty map.
export lemma max_lookup j m : j~k, m~Map k v
    ensures match max m
        None          -> lookup j m == None
        Some (key, d) -> lookup key m == Some d and (has j m implies j <= key)
    proof
        have treap.last_get j (tree m)

# `uncons` gives the smallest key, its value, and the map of the others.
lemma uncons_lookup j m : Ord k, Hash k, j~k, m~Map k v
    ensures match Seq.uncons m
        None                -> lookup j m == None
        Some ((x, d), rest) -> lookup j m == (if j == x then Some d else lookup j rest) and (has j rest implies x < j)
    proof
        have treap.pop_get j (tree m)
        match treap.pop (tree m)
            Some (_, _, rest) -> have treap.has_get j rest
            None              -> auto

# The pairs of a map have its values at its keys.
export lemma list_from_lookup j m : j~k, m~Map k v
    ensures list.lookup j (list.from m) == lookup j m
    proof
        decreasing size m
        have uncons_lookup j m
        match Seq.uncons m
            Some ((x, d), rest) ->
                have list.from m == (x, d) :: list.from rest
                have list_from_lookup j rest
            None                -> have list.from m == []

# The keys of the pairs of a map are its keys.
lemma list_from_has j m : j~k, m~Map k v
    ensures contains (list.keys (list.from m)) j == has j m
    proof
        decreasing size m
        have uncons_lookup j m
        have has_lookup j m
        match Seq.uncons m
            Some ((x, d), rest) ->
                have list.from m == (x, d) :: list.from rest
                have list_from_has j rest
                have has_lookup j rest
            None                -> have list.from m == []

# The keys of a map's pairs are in strictly increasing order.
export lemma list_from_sorted m : m~Map k v
    ensures list.sorted_by (\a b -> a < b) (list.keys (list.from m))
    proof
        decreasing size m
        match Seq.uncons m
            Some ((x, d), rest) ->
                have list.from m == (x, d) :: list.from rest
                have list_from_sorted rest
                match list.keys (list.from rest)
                    y :: _ ->
                        have list_from_has y rest
                        have uncons_lookup y m
                    []     -> auto
            None                -> auto

# Maps with the same values at the same keys are equal (`==`): a map's form
# is decided by its keys and values.
export lemma ext m n : Ord k, Hash k, m~Map k v, n~Map k v, same: forall j : j~k, lookup j m == lookup j n
    ensures m == n
    proof
        have same_get m n
        have treap.ext (tree m) (tree n)
        match m
            Map _ ->
                match n
                    Map _ -> auto

# Maps with the same values have trees with the same values.
lemma same_get m n : Ord k, Hash k, m~Map k v, n~Map k v, same: forall j : j~k, lookup j m == lookup j n
    ensures forall j : j~k, treap.get j (tree m) == treap.get j (tree n)
    proof
        have same j

# Mapping the identity over a map's values changes none.
lemma fmap_same m : Ord k, Hash k, m~Map k v
    ensures forall j : j~k, lookup j (fmap (\x -> x) m) == lookup j m
    proof
        have lookup_fmap j (\x -> x) m

# Mapping `h` then `g` over a map's values is mapping both at once.
lemma fmap_twice g h m : Ord k, Hash k, g~(b -> c), h~(a -> b), m~Map k a
    ensures forall j : j~k, lookup j (fmap (\x -> g (h x)) m) == lookup j (fmap g (fmap h m))
    proof
        have lookup_fmap j (\x -> g (h x)) m
        have lookup_fmap j g (fmap h m)
        have lookup_fmap j h m
