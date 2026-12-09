# monad.ck — computations that pass their results on: the classes
# `Applicative` and `Monad`. Their exports are in the prelude, so every
# module has `Applicative`, `Monad`, `pure`, `map2` and `bind` without an
# import.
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
    # Two that do nothing do nothing. (Nothing else tells the instance: a
    # use passes the type constructor, `map2_pure Option g x y`.)
    lemma map2_pure f g x y : f~ghost (Type -> Type), g~(a -> b -> c), x~a, y~b
        ensures map2 g (the (f a) (pure x)) (the (f b) (pure y)) == pure (g x y)
    # One that does nothing first is `fmap` of the other.
    lemma map2_pure_left g x fb : g~(a -> b -> c), x~a, fb~f b
        ensures map2 g (pure x) fb == fmap (\y -> g x y) fb
    # One that does nothing second is `fmap` of the other.
    lemma map2_pure_right g fa y : g~(a -> b -> c), fa~f a, y~b
        ensures map2 g fa (pure y) == fmap (\x -> g x y) fa
    # Three computations, combined either way, run in the same order.
    lemma map2_assoc g h fa fb fc : g~(a -> b -> d), h~(d -> c -> e), fa~f a, fb~f b, fc~f c
        ensures map2 h (map2 g fa fb) fc == map2 (\x (y, z) -> h (g x y) z) fa (map2 (\y z -> (y, z)) fb fc)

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
internal lemma map2_pure_bind m g x y : m~ghost (Type -> Type), Monad m, g~(a -> b -> c), x~a, y~b
    ensures map2 g (the (m a) (pure x)) (the (m b) (pure y)) == pure (g x y)
    proof
        have Monad.map2_bind g (the (m a) (pure x)) (the (m b) (pure y))
        have Monad.left_id x (\z -> bind (the (m b) (pure y)) (\w -> pure (g z w)))
        have left_id_with y (\w -> pure (g x w)) (the (m a) (pure x))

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
