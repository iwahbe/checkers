# monad.ck — computations that pass their results on: the class `Monad`.
# Its exports are in the prelude, so every module has `Monad`, `pure` and
# `bind` without an import.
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
# `forall` reaches the prover only through `have`. The prover compares
# functions at every value of their parameter's representation, so `a`
# can't be a refined type such as `Nat`: two functions equal at every `Nat`
# may differ at `-1`.
export lemma funext k1 k2 : k1~(a -> b), k2~(a -> b), same: forall x : x~a, k1 x == k2 x
    ensures k1 == k2
    proof
        __builtin

# `bind` gives equal computations for continuations that agree at every
# value, at any monad. From `funext`, so `a` can't be a refined type.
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
