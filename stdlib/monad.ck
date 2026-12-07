# monad.ck — computations that pass their results on: the class `Monad`,
# and `Applicative`, computations combined in order, which every monad is.
# Its exports are in the prelude, so every module has `Monad`, `pure`,
# `bind`, `Applicative`, `map2`, `unit`, `traverse` and `sequence` without
# an import.
module std.monad

# A type constructor whose values are computations giving a value: `pure x`
# gives `x` and does nothing else, and `bind mx k` passes what `mx` gives
# to `k`. Each instance proves the three laws.
export class Monad m
    # The computation that gives `x`.
    fn pure x -> r : x~a, r~m a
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

# `None` stops the computation; `Some x` passes `x` on.
instance Monad Option
    transparent fn pure x
        Some x
    transparent fn bind mx k
        match mx
            None   -> None
            Some x -> k x

# `Err e` stops the computation with its error; `Ok x` passes `x` on.
instance Monad (Result e)
    transparent fn pure x
        Ok x
    transparent fn bind mx k
        match mx
            Ok x  -> k x
            Err e -> Err e

# Every way of choosing: `bind xs k` is the lists `k` gives for each
# element, in order, appended.
instance Monad List
    transparent fn pure x
        [x]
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

# A type constructor whose computations can be combined in order, each
# independent of the other's result: `map2 g fa fb` runs `fa`, then `fb`,
# and gives `g` of their results, and `unit x` gives `x` and does nothing
# else. Every monad is one (the instance below), and no other type is: an
# instance at every monad leaves the class no other.
export class Applicative f
    # `fa`, then `fb`, and `g` of what they gave.
    fn map2 g fa fb -> r : g~(a -> b -> c), fa~f a, fb~f b, r~f c
    # The computation that gives `x`: at a monad, its `pure`.
    fn unit x -> r : x~a, r~f a
    # `g` of each element of `xs`, in order, the computations combined by
    # `map2` (`traverse_def`): at `Result e` it stops at the first `Err`,
    # at `Option` at the first `None`, and at `Io` it runs each action in
    # order. In constant stack, however long `xs` is, at `Option`,
    # `Result e`, `Io` and `IoResult e`; at `List` its stack grows with the
    # length, as `bind` there runs the rest for each element.
    fn traverse g xs -> r : Seq s, g~(Seq.Elem s -> f b), xs~s, r~f (List b)
    # A computation that does nothing, before another, changes nothing.
    lemma identity x fb : x~a, fb~f b
        ensures map2 (\_ y -> y) (unit x) fb == fb
    # Combining computations that do nothing does nothing.
    lemma homomorphism g fa fb x y : g~(a -> b -> c), fa~f a, fb~f b, x~a, y~b, fa == unit x, fb == unit y
        ensures map2 g fa fb == unit (g x y)
    # A computation that does nothing can go first or second.
    lemma interchange g fa y : g~(a -> b -> c), fa~f a, y~b
        ensures map2 g fa (unit y) == map2 (\y1 x1 -> g x1 y1) (unit y) fa
    # Three computations combine the same either way they are grouped.
    lemma composition h g fa fb fc : h~(c -> d -> e), g~(a -> b -> c), fa~f a, fb~f b, fc~f d
        ensures map2 h (map2 g fa fb) fc == map2 (\x (y, z) -> h (g x y) z) fa (map2 (\y z -> (y, z)) fb fc)
    # `traverse` is `g` of the first element, then the rest, combined.
    lemma traverse_def g xs : Seq s, g~(Seq.Elem s -> f b), xs~s
        ensures traverse g xs == match xs
            []        -> unit []
            x :: rest -> map2 (\y ys -> y :: ys) (g x) (traverse g rest)

# Every monad is an applicative: `mb` runs after `ma`, as `bind` orders
# them, and `traverse` is a loop of `bind`s.
instance Applicative m : Monad m
    fn map2 g ma mb
        both g ma mb
    fn unit x
        pure x
    fn traverse g xs
        walk g xs []
    lemma identity x fb
        proof
            have both_identity x fb
    lemma homomorphism g fa fb x y
        proof
            have both_homomorphism g x y (both g fa fb)
    lemma interchange g fa y
        proof
            have both_interchange g fa y
    lemma composition h g fa fb fc
        proof
            have both_composition h g fa fb fc
    lemma traverse_def g xs
        proof
            have walk_def g xs

# Each element's computation, in order: `traverse` of the elements
# themselves. `sequence [Some 1, Some 2]` is `Some [1, 2]`, and
# `sequence [Ok 1, Err "x", Ok 3]` is `Err "x"`.
export fn sequence xs -> r : Applicative m, Seq s, xs~s, Seq.Elem s == m b, r~m (List b)
    traverse (\x -> x) xs

check sequence [Some 1, Some 2] == Some [1, 2]
check sequence [Some 1, None, Some 3] == None
check sequence [Ok 1, Err "x", Ok 3, Err "y"] == Err "x"
check sequence [[1, 2], [3]] == [[1, 3], [2, 3]]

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
        have Applicative.traverse_def g xs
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
        have Applicative.traverse_def g xs
        match xs
            []        -> auto
            x :: rest ->
                match g x
                    Err _ -> auto
                    Ok _  ->
                        match traverse g rest
                            Ok _  -> auto
                            Err _ -> auto

# `fa`, then `fb`, and `g` of what they gave: the instance's `map2`.
fn both g ma mb -> r : Monad m, g~(a -> b -> c), ma~m a, mb~m b, r~m c
    bind ma (\x -> bind mb (\y -> pure (g x y)))

# `v`, a computation of `fa`'s monad: so a statement's monad is `fa`'s.
fn like fa v -> r : Monad m, fa~m a, v~m b, r~m b
    v

# `Applicative`'s laws at `both`, from `Monad`'s: `identity`.
lemma both_identity x fb : Monad m, x~a, fb~m b
    ensures both (\_ y -> y) (pure x) fb == fb
    proof
        have Monad.left_id x (\_ -> bind fb (\y -> pure y))
        have Monad.right_id fb

# `homomorphism`; `fc` only gives the statement its monad.
lemma both_homomorphism g x y fc : Monad m, g~(a -> b -> c), x~a, y~b, fc~m c
    ensures like fc (both g (pure x) (pure y)) == like fc (pure (g x y))
    proof
        have Monad.left_id x (\x1 -> like fc (bind (pure y) (\y1 -> pure (g x1 y1))))
        have Monad.left_id y (\y1 -> like fc (pure (g x y1)))

# `interchange`'s step at each value: `pure y` then `g x`.
lemma pure_after g y fa : Monad m, g~(a -> b -> c), y~b, fa~m a
    ensures forall x : x~a, like fa (bind (pure y) (\y1 -> pure (g x y1))) == like fa (pure (g x y))
    proof
        have Monad.left_id y (\y1 -> like fa (pure (g x y1)))

# `interchange`.
lemma both_interchange g fa y : Monad m, g~(a -> b -> c), fa~m a, y~b
    ensures both g fa (pure y) == both (\y1 x1 -> g x1 y1) (pure y) fa
    proof
        have pure_after g y fa
        have bind_ext fa (\x -> bind (pure y) (\y1 -> pure (g x y1))) (\x -> pure (g x y))
        have Monad.left_id y (\y1 -> bind fa (\x1 -> pure (g x1 y1)))

# `pure` then `k`, at each value: `k` of it.
lemma left_id_all g k fa : Monad m, g~(a -> b), k~(b -> m c), fa~m a
    ensures forall x : x~a, bind (pure (g x)) k == k (g x)
    proof
        have Monad.left_id (g x) k

# `composition`'s left side at each value of `fa`: `fb` and `fc` nested.
lemma comp_left_at h g fa fb fc x : Monad m, h~(c -> d -> e), g~(a -> b -> c), fa~m a, fb~m b, fc~m d, x~a
    ensures bind (bind fb (\y -> pure (g x y))) (\p -> bind fc (\z -> pure (h p z))) == bind fb (\y -> bind fc (\z -> pure (h (g x y) z)))
    proof
        have Monad.assoc fb (\y -> pure (g x y)) (\p -> bind fc (\z -> pure (h p z)))
        have left_id_all (\y -> g x y) (\p -> bind fc (\z -> pure (h p z))) fb
        have bind_ext fb (\y -> bind (pure (g x y)) (\p -> bind fc (\z -> pure (h p z)))) (\y -> bind fc (\z -> pure (h (g x y) z)))

lemma comp_left h g fa fb fc : Monad m, h~(c -> d -> e), g~(a -> b -> c), fa~m a, fb~m b, fc~m d
    ensures forall x : x~a, bind (bind fb (\y -> pure (g x y))) (\p -> bind fc (\z -> pure (h p z))) == bind fb (\y -> bind fc (\z -> pure (h (g x y) z)))
    proof
        have comp_left_at h g fa fb fc x

# `composition`'s right side at each value of `fa` and `fb`.
lemma comp_right_yz h g fa fb fc x y : Monad m, h~(c -> d -> e), g~(a -> b -> c), fa~m a, fb~m b, fc~m d, x~a, y~b
    ensures bind (bind fc (\z -> pure (y, z))) (\(y1, z1) -> pure (h (g x y1) z1)) == bind fc (\z -> pure (h (g x y) z))
    proof
        have Monad.assoc fc (\z -> pure (y, z)) (\(y1, z1) -> pure (h (g x y1) z1))
        have left_id_all (\z -> (y, z)) (\(y1, z1) -> pure (h (g x y1) z1)) fc
        have bind_ext fc (\z -> bind (pure (y, z)) (\(y1, z1) -> pure (h (g x y1) z1))) (\z -> pure (h (g x y) z))

lemma comp_right_y h g fa fb fc x : Monad m, h~(c -> d -> e), g~(a -> b -> c), fa~m a, fb~m b, fc~m d, x~a
    ensures forall y : y~b, bind (bind fc (\z -> pure (y, z))) (\(y1, z1) -> pure (h (g x y1) z1)) == bind fc (\z -> pure (h (g x y) z))
    proof
        have comp_right_yz h g fa fb fc x y

# `composition`'s right side at each value of `fa`: `fb` and `fc` nested.
lemma comp_right_at h g fa fb fc x : Monad m, h~(c -> d -> e), g~(a -> b -> c), fa~m a, fb~m b, fc~m d, x~a
    ensures bind (bind fb (\y -> bind fc (\z -> pure (y, z)))) (\(y1, z1) -> pure (h (g x y1) z1)) == bind fb (\y -> bind fc (\z -> pure (h (g x y) z)))
    proof
        have Monad.assoc fb (\y -> bind fc (\z -> pure (y, z))) (\(y1, z1) -> pure (h (g x y1) z1))
        have comp_right_y h g fa fb fc x
        have bind_ext fb (\y -> bind (bind fc (\z -> pure (y, z))) (\(y1, z1) -> pure (h (g x y1) z1))) (\y -> bind fc (\z -> pure (h (g x y) z)))

lemma comp_right h g fa fb fc : Monad m, h~(c -> d -> e), g~(a -> b -> c), fa~m a, fb~m b, fc~m d
    ensures forall x : x~a, bind (bind fb (\y -> bind fc (\z -> pure (y, z)))) (\(y1, z1) -> pure (h (g x y1) z1)) == bind fb (\y -> bind fc (\z -> pure (h (g x y) z)))
    proof
        have comp_right_at h g fa fb fc x

# `composition`: both sides are `fa`, `fb` and `fc` nested.
lemma both_composition h g fa fb fc : Monad m, h~(c -> d -> e), g~(a -> b -> c), fa~m a, fb~m b, fc~m d
    ensures both h (both g fa fb) fc == both (\x (y, z) -> h (g x y) z) fa (both (\y z -> (y, z)) fb fc)
    proof
        have Monad.assoc fa (\x -> bind fb (\y -> pure (g x y))) (\p -> bind fc (\z -> pure (h p z)))
        have comp_left h g fa fb fc
        have bind_ext fa (\x -> bind (bind fb (\y -> pure (g x y))) (\p -> bind fc (\z -> pure (h p z)))) (\x -> bind fb (\y -> bind fc (\z -> pure (h (g x y) z))))
        have comp_right h g fa fb fc
        have bind_ext fa (\x -> bind (bind fb (\y -> bind fc (\z -> pure (y, z)))) (\(y1, z1) -> pure (h (g x y1) z1))) (\x -> bind fb (\y -> bind fc (\z -> pure (h (g x y) z))))

# The elements of `acc`, last first, then `ys`.
fn onto acc ys -> r : acc~List a, ys~List a, r~List a
    match acc
        []        -> ys
        y :: rest -> onto rest (y :: ys)

# `g` of each element, in order, the results put in front of `acc`'s, reversed.
fn walk g xs acc -> r : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s, acc~List b, r~m (List b)
    decreasing size xs
    match xs
        []        -> pure (onto acc [])
        x :: rest -> bind (g x) (\y -> walk g rest (y :: acc))

# What `traverse` is: `g` of the first, then the rest, joined by `both`.
fn chain g xs -> r : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s, r~m (List b)
    match xs
        []        -> pure []
        x :: rest -> bind (g x) (\y -> bind (chain g rest) (\ys -> pure (y :: ys)))

# `chain`'s step, then the reversed results put in front, at each value.
lemma cons_then_all g rest acc : Monad m, Seq s, g~(Seq.Elem s -> m b), rest~s, acc~List b
    ensures forall y : y~b, bind (bind (chain g rest) (\ys -> pure (y :: ys))) (\zs -> pure (onto acc zs)) == bind (chain g rest) (\ys -> pure (onto (y :: acc) ys))
    proof
        have Monad.assoc (chain g rest) (\ys -> pure (y :: ys)) (\zs -> pure (onto acc zs))
        have left_id_all (\ys -> y :: ys) (\zs -> pure (onto acc zs)) (chain g rest)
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

# `walk` from nothing is `chain`'s first step.
lemma walk_def g xs : Monad m, Seq s, g~(Seq.Elem s -> m b), xs~s
    ensures walk g xs [] == match xs
        []        -> like (walk g xs []) (pure [])
        x :: rest -> both (\y ys -> y :: ys) (g x) (walk g rest [])
    proof
        have walk_nil g xs
        match xs
            []        -> auto
            _ :: rest -> have walk_nil g rest
