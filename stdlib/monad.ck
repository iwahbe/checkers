# monad.ck — computations that pass their results on: the classes
# `Applicative` and `Monad`, and `traverse` and `sequence`. Their exports
# are in the prelude, so every module has `Applicative`, `Monad`, `pure`,
# `map2`, `traverse`, `sequence` and `bind` without an import.
module std.monad

# A type constructor whose values are computations giving a value, run one
# after another: `pure x` gives `x` and does nothing else, and `map2 g fa
# fb` runs `fa`, then `fb`, and gives `g` of what they gave. Each instance
# proves the four laws.
export class Applicative f : Functor f
    # The computation that gives `x`.
    fn pure x -> r : x~a, r~f a
    # `fa`, then `fb`, giving `g` of what they gave.
    fn map2 g fa fb -> r : g~(a -> b -> c), fa~f a, fb~f b, r~f c
    # Two that do nothing do nothing. (`px` and `py` tell the instance.)
    lemma map2_pure g x y px py : g~(a -> b -> c), x~a, y~b, px~f a, py~f b, px == pure x, py == pure y
        ensures map2 g px py == pure (g x y)
    # One that does nothing first is `fmap` of the other.
    lemma map2_pure_left g x fb : g~(a -> b -> c), x~a, fb~f b
        ensures map2 g (pure x) fb == fmap (\y -> g x y) fb
    # One that does nothing second is `fmap` of the other.
    lemma map2_pure_right g fa y : g~(a -> b -> c), fa~f a, y~b
        ensures map2 g fa (pure y) == fmap (\x -> g x y) fa
    # Three computations, combined either way, run in the same order.
    lemma map2_assoc g h fa fb fc : g~(a -> b -> d), h~(d -> c -> e), fa~f a, fb~f b, fc~f c
        ensures map2 h (map2 g fa fb) fc == map2 (\x (y, z) -> h (g x y) z) fa (map2 (\y z -> (y, z)) fb fc)
    # `g` of each element of `xs`, in order, the computations combined by
    # `map2` (`traverse_nil`, `traverse_cons`): at `Result e` it stops at the first `Err`,
    # at `Option` at the first `None`, and at `Io` it runs each action in
    # order. The default is the two lemmas' recursion, whose stack grows
    # with the sequence; each instance of the standard library writes one
    # in constant stack.
    transparent fn traverse g xs -> r : Seq s, g~(Seq.Elem s -> f b), xs~s, r~f (List b)
        match xs
            []        -> pure []
            x :: rest -> map2 (\y ys -> y :: ys) (g x) (traverse g rest)
    # `traverse` of no elements gives no results.
    lemma traverse_nil g xs : Seq s, g~(Seq.Elem s -> f b), xs~s, Seq.uncons xs == None
        ensures traverse g xs == pure []
    # `traverse` is `g` of the first element, then the rest, combined.
    lemma traverse_cons g xs x rest : Seq s, g~(Seq.Elem s -> f b), xs~s, x~Seq.Elem s, rest~s, Seq.uncons xs == Some (x, rest)
        ensures traverse g xs == map2 (\y ys -> y :: ys) (g x) (traverse g rest)

# An applicative whose next computation may depend on what the last one
# gave: `bind mx k` passes what `mx` gives to `k`. Each instance proves
# the three laws, and that `map2` is two binds.
export class Monad m : Applicative m
    # `mx`, then `k` with what it gave.
    fn bind mx k -> r : mx~m a, k~(a -> m b), r~m b
    # `pure x` passed to `k` is `k x`.
    lemma left_id x k : x~a, k~(a -> m b)
        ensures bind (pure x) k == k x
    # Passing each result to `pure` changes nothing.
    lemma right_id mx : mx~m a
        ensures bind mx (\x -> pure x) == mx
    # Binds nest either way.
    lemma assoc mx k h : mx~m a, k~(a -> m b), h~(b -> m c)
        ensures bind (bind mx k) h == bind mx (\x -> bind (k x) h)
    # `map2` is `bind` twice.
    lemma map2_bind g ma mb : g~(a -> b -> c), ma~m a, mb~m b
        ensures map2 g ma mb == bind ma (\x -> bind mb (\y -> pure (g x y)))

# Function extensionality: functions that agree at every argument are
# equal. An axiom: true of every function, but not provable, since a
# `forall` reaches the prover only through `have`. Functions are compared
# at the values of their parameter's type, so it holds at a refined type
# such as `Nat` too: two functions equal at every `Nat` are equal.
export lemma funext k1 k2 : k1~(a -> b), k2~(a -> b), same: forall x : x~a, k1 x == k2 x
    ensures k1 == k2
    proof
        __builtin

# `bind` gives equal computations for continuations that agree at every
# value, at any monad. From `funext`.
export lemma bind_ext mx k1 k2 : Monad m, mx~m a, k1~(a -> m b), k2~(a -> m b), same: forall x : x~a, k1 x == k2 x
    ensures bind mx k1 == bind mx k2
    proof
        have funext k1 k2

# The applicative laws at a monad, from its laws: `map2` is `bind` twice
# (`map2_bind`), so an instance whose `map2` is that proves its own with
# these.

# `left_id` with the continuation chosen by `x`: at every `x` (`ma`'s
# type tells the monad).
internal lemma left_id_all y k ma : Monad m, y~b, k~(a -> b -> m c), ma~m a
    ensures forall x : x~a, bind (pure y) (k x) == k x y
    proof
        have Monad.left_id y (k x)

# `left_id`, where `ma`'s type tells the monad.
internal lemma left_id_with y k ma : Monad m, y~b, k~(b -> m c), ma~m a
    ensures bind (pure y) k == k y
    proof
        have Monad.left_id y k

# `map2` of two `pure`s is `pure`.
internal lemma map2_pure_bind g x y px py : Monad m, g~(a -> b -> c), x~a, y~b, px~m a, py~m b, px == pure x, py == pure y
    ensures map2 g px py == pure (g x y)
    proof
        have Monad.map2_bind g px py
        have Monad.left_id x (\z -> bind py (\w -> pure (g z w)))
        have left_id_with y (\w -> pure (g x w)) px

# `map2` with `pure x` first is `bind` of the second.
internal lemma map2_pure_left_bind g x mb : Monad m, g~(a -> b -> c), x~a, mb~m b
    ensures map2 g (pure x) mb == bind mb (\y -> pure (g x y))
    proof
        have Monad.map2_bind g (pure x) mb
        have Monad.left_id x (\z -> bind mb (\y -> pure (g z y)))

# `map2` with `pure y` second is `bind` of the first.
internal lemma map2_pure_right_bind g ma y : Monad m, g~(a -> b -> c), ma~m a, y~b
    ensures map2 g ma (pure y) == bind ma (\x -> pure (g x y))
    proof
        have Monad.map2_bind g ma (pure y)
        have left_id_all y (\x z -> pure (g x z)) ma
        have bind_ext ma (\x -> bind (pure y) (\z -> pure (g x z))) (\x -> pure (g x y))

# `map2 h (map2 g ma mb) mc`, at each value of `ma`: three binds.
internal lemma assoc_left_at g h ma mb mc : Monad m, g~(a -> b -> d), h~(d -> c -> e), ma~m a, mb~m b, mc~m c
    ensures forall x : x~a, bind (bind mb (\y -> pure (g x y))) (\p -> bind mc (\z -> pure (h p z))) == bind mb (\y -> bind mc (\z -> pure (h (g x y) z)))
    proof
        have Monad.assoc mb (\y -> pure (g x y)) (\p -> bind mc (\z -> pure (h p z)))
        have left_id_at g h x mb mc
        have bind_ext mb (\y -> bind (pure (g x y)) (\p -> bind mc (\z -> pure (h p z)))) (\y -> bind mc (\z -> pure (h (g x y) z)))

internal lemma left_id_at g h x mb mc : Monad m, g~(a -> b -> d), h~(d -> c -> e), x~a, mb~m b, mc~m c
    ensures forall y : y~b, bind (pure (g x y)) (\p -> bind mc (\z -> pure (h p z))) == bind mc (\z -> pure (h (g x y) z))
    proof
        have Monad.left_id (g x y) (\p -> bind mc (\z -> pure (h p z)))

# The pairs of `mb` and `mc` bound to `H x`, at each value of `ma`.
internal lemma assoc_right_at g h ma mb mc : Monad m, g~(a -> b -> d), h~(d -> c -> e), ma~m a, mb~m b, mc~m c
    ensures forall x : x~a, bind (bind mb (\y -> bind mc (\z -> pure (y, z)))) (\q -> pure ((\x2 (y, z) -> h (g x2 y) z) x q)) == bind mb (\y -> bind mc (\z -> pure (h (g x y) z)))
    proof
        have Monad.assoc mb (\y -> bind mc (\z -> pure (y, z))) (\q -> pure ((\x2 (y, z) -> h (g x2 y) z) x q))
        have pair_at g h x mb mc
        have bind_ext mb (\y -> bind (bind mc (\z -> pure (y, z))) (\q -> pure ((\x2 (y, z) -> h (g x2 y) z) x q))) (\y -> bind mc (\z -> pure (h (g x y) z)))

internal lemma pair_at g h x mb mc : Monad m, g~(a -> b -> d), h~(d -> c -> e), x~a, mb~m b, mc~m c
    ensures forall y : y~b, bind (bind mc (\z -> pure (y, z))) (\q -> pure ((\x2 (y, z) -> h (g x2 y) z) x q)) == bind mc (\z -> pure (h (g x y) z))
    proof
        have Monad.assoc mc (\z -> pure (y, z)) (\q -> pure ((\x2 (y, z) -> h (g x2 y) z) x q))
        have left_id_pair y (\q -> pure ((\x2 (y, z) -> h (g x2 y) z) x q)) mc
        have bind_ext mc (\z -> bind (pure (y, z)) (\q -> pure ((\x2 (y, z) -> h (g x2 y) z) x q))) (\z -> pure (h (g x y) z))

internal lemma left_id_pair y q mc : Monad m, y~b, q~((b, c) -> m e), mc~m c
    ensures forall z : z~c, bind (pure (y, z)) q == q (y, z)
    proof
        have Monad.left_id (y, z) q

# `map2_assoc` at a monad.
internal lemma map2_assoc_bind g h ma mb mc : Monad m, g~(a -> b -> d), h~(d -> c -> e), ma~m a, mb~m b, mc~m c
    ensures map2 h (map2 g ma mb) mc == map2 (\x (y, z) -> h (g x y) z) ma (map2 (\y z -> (y, z)) mb mc)
    proof
        have Monad.map2_bind g ma mb
        have Monad.map2_bind h (map2 g ma mb) mc
        have Monad.map2_bind (\y z -> (y, z)) mb mc
        have Monad.map2_bind (\x (y, z) -> h (g x y) z) ma (map2 (\y z -> (y, z)) mb mc)
        have Monad.assoc ma (\x -> bind mb (\y -> pure (g x y))) (\p -> bind mc (\z -> pure (h p z)))
        have assoc_left_at g h ma mb mc
        have assoc_right_at g h ma mb mc
        have bind_ext ma (\x -> bind (bind mb (\y -> pure (g x y))) (\p -> bind mc (\z -> pure (h p z)))) (\x -> bind mb (\y -> bind mc (\z -> pure (h (g x y) z))))
        have bind_ext ma (\x -> bind (bind mb (\y -> bind mc (\z -> pure (y, z)))) (\q -> pure ((\x2 (y, z) -> h (g x2 y) z) x q))) (\x -> bind mb (\y -> bind mc (\z -> pure (h (g x y) z))))

# `None` stops the computation; `Some x` passes `x` on.
instance Applicative Option
    transparent fn pure x
        Some x
    transparent fn map2 g fa fb
        match fa
            None   -> None
            Some x ->
                match fb
                    None   -> None
                    Some y -> Some (g x y)
    # A loop of `bind`s, stopping at the first failure.
    fn traverse g xs -> r : Seq s, g~(Seq.Elem s -> Option b), xs~s, r~Option (List b), r == walk g xs []
        walk g xs []
    lemma traverse_nil g xs
        proof
            have walk_def g xs
    lemma traverse_cons g xs x rest
        proof
            have traverse g rest == walk g rest []
            have walk_cons g xs x rest

instance Monad Option
    transparent fn bind mx k
        match mx
            None   -> None
            Some x -> k x

# `Err e` stops the computation with its error; `Ok x` passes `x` on.
instance Applicative (Result e)
    transparent fn pure x
        Ok x
    transparent fn map2 g fa fb
        match fa
            Err e -> Err e
            Ok x  ->
                match fb
                    Err e -> Err e
                    Ok y  -> Ok (g x y)
    # A loop of `bind`s, stopping at the first failure.
    fn traverse g xs -> r : Seq s, g~(Seq.Elem s -> Result e b), xs~s, r~Result e (List b), r == walk g xs []
        walk g xs []
    lemma traverse_nil g xs
        proof
            have walk_def g xs
    lemma traverse_cons g xs x rest
        proof
            have traverse g rest == walk g rest []
            have walk_cons g xs x rest

instance Monad (Result e)
    transparent fn bind mx k
        match mx
            Ok x  -> k x
            Err e -> Err e

# Every way of choosing: `map2 g xs ys` is `g x y` for each `x` and then
# each `y`.
instance Applicative List
    transparent fn pure x
        [x]
    transparent fn map2 g xs ys
        flat_map (\x -> flat_map (\y -> [g x y]) ys) xs
    lemma map2_pure_left g x ys
        proof
            have map2_pure_left_bind g x ys
            have flat_map_single (\y -> g x y) ys
    lemma map2_pure_right g xs y
        proof
            have map2_pure_right_bind g xs y
            have flat_map_single (\x -> g x y) xs
    lemma map2_assoc g h xs ys zs
        proof
            have map2_assoc_bind g h xs ys zs
    # Each element's lists combined as it goes, last first: in constant
    # stack, as `map2` here runs at once.
    fn traverse g xs -> r : Seq s, g~(Seq.Elem s -> List b), xs~s, r~List (List b), r == collect (\fy fys -> map2 (\y ys -> y :: ys) fy fys) g (elems xs []) [[]]
        collect (\fy fys -> map2 (\y ys -> y :: ys) fy fys) g (elems xs []) [[]]
    lemma traverse_nil g xs
        proof
            have strict_def (\fy fys -> map2 (\y ys -> y :: ys) fy fys) g xs [[]]
    lemma traverse_cons g xs x rest
        proof
            have traverse g rest == collect (\fy fys -> map2 (\y ys -> y :: ys) fy fys) g (elems rest []) [[]]
            have strict_cons (\fy fys -> map2 (\y ys -> y :: ys) fy fys) g xs x rest [[]]

# Every way of choosing: `bind xs k` is the lists `k` gives for each
# element, in order, appended.
instance Monad List
    transparent fn bind xs k
        flat_map k xs
    lemma left_id x k
        proof
            have append_nil (k x)
    lemma right_id xs
        proof
            have flat_map_pure xs
    lemma assoc xs k h
        proof
            have flat_map_assoc xs k h

# The lists `k` gives for each element of `xs`, in order, appended.
fn flat_map k xs -> r : k~(a -> List b), xs~List a, r~List b
    match xs
        []        -> []
        x :: rest -> k x ++ flat_map k rest

# `k` applied to each element, as one-element lists appended, is `fmap k`.
lemma flat_map_single k xs : k~(a -> b), xs~List a
    ensures flat_map (\x -> [k x]) xs == fmap k xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have flat_map_single k rest

lemma append_nil xs : xs~List a
    ensures xs ++ [] == xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have append_nil rest

lemma append_assoc xs ys zs : xs~List a, ys~List a, zs~List a
    ensures (xs ++ ys) ++ zs == xs ++ (ys ++ zs)
    proof
        match xs
            []        -> auto
            _ :: rest -> have append_assoc rest ys zs

lemma flat_map_pure xs : xs~List a
    ensures flat_map (\x -> [x]) xs == xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have flat_map_pure rest

# `flat_map` of an append is the two appended.
lemma flat_map_append xs ys h : xs~List a, ys~List a, h~(a -> List b)
    ensures flat_map h (xs ++ ys) == flat_map h xs ++ flat_map h ys
    proof
        match xs
            []        -> auto
            x :: rest ->
                have flat_map_append rest ys h
                have append_assoc (h x) (flat_map h rest) (flat_map h ys)

lemma flat_map_assoc xs k h : xs~List a, k~(a -> List b), h~(b -> List c)
    ensures flat_map h (flat_map k xs) == flat_map (\x -> flat_map h (k x)) xs
    proof
        match xs
            []        -> auto
            x :: rest ->
                have flat_map_assoc rest k h
                have flat_map_append (k x) (flat_map k rest) h

# Each element's computation, in order: `traverse` of the elements
# themselves. `sequence [Some 1, Some 2]` is `Some [1, 2]`, and
# `sequence [Ok 1, Err "x", Ok 3]` is `Err "x"`.
export fn sequence xs -> r : Applicative m, Seq s, xs~s, Seq.Elem s == m b, r~m (List b)
    traverse (\x -> x) xs

# `traverse_nil` and `traverse_cons` as one statement.
lemma traverse_def g xs : Applicative f, Seq s, g~(Seq.Elem s -> f b), xs~s
    ensures traverse g xs == match xs
        []        -> pure []
        x :: rest -> map2 (\y ys -> y :: ys) (g x) (traverse g rest)
    proof
        match xs
            []        -> have Applicative.traverse_nil g xs
            x :: rest -> have Applicative.traverse_cons g xs x rest

# At `Option`: `Some` of each element's value while every element gives
# one, else `None`.
export lemma traverse_option g xs : Seq s, g~(Seq.Elem s -> Option b), xs~s
    ensures traverse g xs == match xs
        []        -> Some []
        x :: rest ->
            match g x
                None   -> None
                Some y ->
                    match traverse g rest
                        Some ys -> Some (y :: ys)
                        None    -> None
    proof
        have traverse_def g xs
        match xs
            []        -> auto
            x :: rest ->
                match g x
                    None   -> auto
                    Some _ ->
                        match traverse g rest
                            Some _ -> auto
                            None   -> auto

# At `Result e`: `Ok` of each element's value while every element gives
# one, else the first `Err`.
export lemma traverse_result g xs : Seq s, g~(Seq.Elem s -> Result e b), xs~s
    ensures traverse g xs == match xs
        []        -> Ok []
        x :: rest ->
            match g x
                Err e -> Err e
                Ok y  ->
                    match traverse g rest
                        Ok ys -> Ok (y :: ys)
                        Err e -> Err e
    proof
        have traverse_def g xs
        match xs
            []        -> auto
            x :: rest ->
                match g x
                    Err _ -> auto
                    Ok _  ->
                        match traverse g rest
                            Ok _  -> auto
                            Err _ -> auto

# `List`'s `traverse`: the elements of `xs`, last first, in front of
# `acc`.
fn elems xs acc -> r : Seq s, xs~s, acc~List (Seq.Elem s), r~List (Seq.Elem s)
    decreasing size xs
    match xs
        []        -> acc
        x :: rest -> elems rest (x :: acc)

# `g` of each of `ys`, first to last, each joined in front of `acc` by
# `cons` (`map2` of `::`).
fn collect cons g ys acc -> r : cons~(f b -> f (List b) -> f (List b)), g~(a -> f b), ys~List a, acc~f (List b), r~f (List b)
    match ys
        []        -> acc
        y :: rest -> collect cons g rest (cons (g y) acc)

# The strict loop at a sequence of a first element and a rest.
lemma strict_cons cons g xs x rest a : Seq s, cons~(f b -> f (List b) -> f (List b)), g~(Seq.Elem s -> f b), xs~s, x~Seq.Elem s, rest~s, a~f (List b), Seq.uncons xs == Some (x, rest)
    ensures collect cons g (elems xs []) a == cons (g x) (collect cons g (elems rest []) a)
    proof
        have strict_def cons g xs a

# The strict loop is `traverse`'s value (`traverse_nil`, `traverse_cons`), with `map2` of `::` as
# `cons` and `pure []` as `a`.
lemma strict_def cons g xs a : Seq s, cons~(f b -> f (List b) -> f (List b)), g~(Seq.Elem s -> f b), xs~s, a~f (List b)
    ensures collect cons g (elems xs []) a == match xs
        []        -> a
        x :: rest -> cons (g x) (collect cons g (elems rest []) a)
    proof
        have collect_elems cons g xs [] a
        match xs
            []        -> auto
            _ :: rest -> have collect_elems cons g rest [] a

# `g` of each element of `xs`, first to last, joined in front of `a`.
fn joined cons g xs a -> r : Seq s, cons~(f b -> f (List b) -> f (List b)), g~(Seq.Elem s -> f b), xs~s, a~f (List b), r~f (List b)
    match xs
        []        -> a
        x :: rest -> cons (g x) (joined cons g rest a)

# Collecting the elements reversed in front of `zs` is joining them in
# front of `a` first.
lemma collect_elems cons g xs zs a : Seq s, cons~(f b -> f (List b) -> f (List b)), g~(Seq.Elem s -> f b), xs~s, zs~List (Seq.Elem s), a~f (List b)
    ensures collect cons g (elems xs zs) a == collect cons g zs (joined cons g xs a)
    proof
        decreasing size xs
        match xs
            []        -> auto
            x :: rest -> have collect_elems cons g rest (x :: zs) a

# `v`, a computation of `fa`'s monad: so a statement's monad is `fa`'s.
fn like fa v -> r : Monad m, fa~m a, v~m b, r~m b
    v

# `pure` then `k`, at each value: `k` of it.
lemma pure_then_all g k fa : Monad m, g~(a -> b), k~(b -> m c), fa~m a
    ensures forall x : x~a, bind (pure (g x)) k == k (g x)
    proof
        have Monad.left_id (g x) k

# The elements of `acc`, last first, then `ys`.
fn onto acc ys -> r : acc~List a, ys~List a, r~List a
    match acc
        []        -> ys
        y :: rest -> onto rest (y :: ys)

# `g` of each element, in order, the results put in front of `acc`'s, reversed.
internal fn walk g xs acc -> r : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s, acc~List b, r~m (List b)
    decreasing size xs
    match xs
        []        -> pure (onto acc [])
        x :: rest -> bind (g x) (\y -> walk g rest (y :: acc))

# What `traverse` is: `g` of the first, then the rest, joined by `bind`.
fn chain g xs -> r : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s, r~m (List b)
    match xs
        []        -> pure []
        x :: rest -> bind (g x) (\y -> bind (chain g rest) (\ys -> pure (y :: ys)))

# `chain`'s step, then the reversed results put in front, at each value.
lemma cons_then_all g rest acc : Monad m, Seq s, g~(Seq.Elem s -> m b), rest~s, acc~List b
    ensures forall y : y~b, bind (bind (chain g rest) (\ys -> pure (y :: ys))) (\zs -> pure (onto acc zs)) == bind (chain g rest) (\ys -> pure (onto (y :: acc) ys))
    proof
        have Monad.assoc (chain g rest) (\ys -> pure (y :: ys)) (\zs -> pure (onto acc zs))
        have pure_then_all (\ys -> y :: ys) (\zs -> pure (onto acc zs)) (chain g rest)
        have bind_ext (chain g rest) (\ys -> bind (pure (y :: ys)) (\zs -> pure (onto acc zs))) (\ys -> pure (onto (y :: acc) ys))

# `walk_chain` for the rest, at each value of the first.
lemma walk_chain_cons g rest acc : Monad m, Seq s, g~(Seq.Elem s -> m b), rest~s, acc~List b
    ensures forall y : y~b, walk g rest (y :: acc) == bind (chain g rest) (\ys -> pure (onto (y :: acc) ys))
    proof
        decreasing 2 * Seq.len rest + 1
        have walk_chain g rest (y :: acc)

# `chain` at a sequence of a first element and a rest.
lemma chain_cons g xs x rest : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s, x~Seq.Elem s, rest~s, Seq.uncons xs == Some (x, rest)
    ensures chain g xs == bind (g x) (\y -> bind (chain g rest) (\ys -> pure (y :: ys)))

# The loop gives what `chain` does, `acc`'s elements reversed in front.
lemma walk_chain g xs acc : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s, acc~List b
    ensures walk g xs acc == bind (chain g xs) (\ys -> pure (onto acc ys))
    proof
        decreasing 2 * Seq.len xs
        have Seq.len_uncons xs
        match xs
            []        -> have Monad.left_id [] (\ys -> like (walk g xs acc) (pure (onto acc ys)))
            x :: rest ->
                have walk g xs acc == bind (g x) (\y -> walk g rest (y :: acc))
                have chain_cons g xs x rest
                have walk_chain_cons g rest acc
                have bind_ext (g x) (\y -> walk g rest (y :: acc)) (\y -> bind (chain g rest) (\ys -> pure (onto (y :: acc) ys)))
                have Monad.assoc (g x) (\y -> bind (chain g rest) (\ys -> pure (y :: ys))) (\zs -> pure (onto acc zs))
                have cons_then_all g rest acc
                have bind_ext (g x) (\y -> bind (bind (chain g rest) (\ys -> pure (y :: ys))) (\zs -> pure (onto acc zs))) (\y -> bind (chain g rest) (\ys -> pure (onto (y :: acc) ys)))

# Nothing put in front of `ys` is `ys`.
lemma onto_nil_all g xs : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s
    ensures forall ys : ys~List b, like (chain g xs) (pure (onto [] ys)) == like (chain g xs) (pure ys)

# The loop from nothing gives what `chain` does.
lemma walk_nil g xs : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s
    ensures walk g xs [] == chain g xs
    proof
        have walk_chain g xs []
        have onto_nil_all g xs
        have bind_ext (chain g xs) (\ys -> pure (onto [] ys)) (\ys -> pure ys)
        have Monad.right_id (chain g xs)

# The loop at a sequence of a first element and a rest.
internal lemma walk_cons g xs x rest : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s, x~Seq.Elem s, rest~s, Seq.uncons xs == Some (x, rest)
    ensures walk g xs [] == map2 (\y ys -> y :: ys) (g x) (walk g rest [])
    proof
        have walk_def g xs

# The loop from nothing is `traverse`'s value (`traverse_nil`,
# `traverse_cons`): `traverse` at a monad.
internal lemma walk_def g xs : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s
    ensures walk g xs [] == match xs
        []        -> pure []
        x :: rest -> map2 (\y ys -> y :: ys) (g x) (walk g rest [])
    proof
        have walk_nil g xs
        match xs
            []        -> auto
            x :: rest ->
                have walk_nil g rest
                have Monad.map2_bind (\y ys -> y :: ys) (g x) (walk g rest [])
