# io.ck — actions: what a program does to the world outside it (SPEC §8).
module std.io

import std.monad

# Everything outside the program: what an action runs on. Only the runtime
# has one, so nothing runs an action while a program is compiled.
export abstract enum World

# An action that, run, may read or change the world, and gives an `a`.
# Building one does nothing: `terminal.print_line "hi" term` is the action
# of printing, and two such values are the same action. Only the runtime
# runs one: `main`'s, a behaviour's (`when`) and a fork's. Actions are
# joined with `bind`, written as a `do` block. Built in: an action is a
# function of the world.
export abstract enum Io +a

# An action to run exactly once, written `own (Io a)`: one that holds a
# resource (an open file, a function to call exactly once). It is an `Io a`
# in every other way.
enum IoOnce a

# `pure x` does nothing and gives `x`, which may be a resource; `map2 g
# act1 act2` runs `act1`, then `act2`, and gives `g` of what they gave.
# Its laws are proved from the monad laws.
instance Applicative Io
    fn pure x -> r : x~own a, r~Io a
        __builtin
    fn map2 g act1 act2
        bind act1 (\x -> bind act2 (\y -> pure (g x y)))
    # A loop of `bind`s: in constant stack, as the default can't be here.
    fn traverse g xs -> r : Seq s, g~(Seq.Elem s -> Io b), xs~s, r~Io (List b), r == monad.walk g xs []
        monad.walk g xs []
    lemma traverse_nil g xs
        proof
            have monad.walk_def g xs
    lemma traverse_cons g xs x rest
        proof
            have traverse g rest == monad.walk g rest []
            have monad.walk_cons g xs x rest
    lemma map2_pure g x y act1 act2
        proof
            have monad.map2_pure_bind g x y act1 act2
    lemma map2_pure_left g x act
        proof
            have Monad.left_id x (\z -> bind act (\y -> pure (g z y)))
    lemma map2_pure_right g act y
        proof
            have monad.map2_pure_right_bind g act y
    lemma map2_assoc g h act1 act2 act3
        proof
            have monad.map2_assoc_bind g h act1 act2 act3

# `bind act k` runs `act`, then the action `k` makes of what it gave. `k`
# is called exactly once, so it may hold a resource. The laws are axioms:
# actions are equal when they do the same, and the prover sees nothing of
# what an action does; `map2_bind` is `map2`'s definition.
instance Monad Io
    fn bind act k -> r : act~own (Io a), k~own (a -> Io b), r~Io b
        __builtin
    lemma left_id x k
        proof
            __builtin
    lemma right_id act
        proof
            __builtin
    lemma assoc act k h
        proof
            __builtin

# `g` applied to what the action gives.
instance Functor Io
    fn fmap g act
        bind act (pure_of g)
    lemma fmap_id act
        proof
            have pure_of_id act
            have bind_ext act (pure_of (\x -> x)) (\x -> pure x)
            have Monad.right_id act
    lemma fmap_comp g h act
        proof
            have Monad.assoc act (pure_of h) (pure_of g)
            have pure_of_comp g h act
            have bind_ext act (pure_of (\x -> g (h x))) (\x -> bind (pure_of h x) (pure_of g))

# `fmap`'s continuation: the action giving `g x`.
fn pure_of g x -> r : g~(a -> b), x~a, r~Io b
    pure (g x)

# `act` fixes the type of the `forall`'s variable.
lemma pure_of_id act : act~Io a
    ensures forall x : x~a, pure_of (\y -> y) x == pure x

lemma pure_of_comp g h act : g~(b -> c), h~(a -> b), act~Io a
    ensures forall x : x~a, pure_of (\y -> g (h y)) x == bind (pure_of h x) (pure_of g)
    proof
        have Monad.left_id (h x) (pure_of g)

# An action that may fail: run, it gives `Ok x`, or stops with `Err e` and
# runs nothing after it in a `do` block. `lift` makes an action one, `from`
# a `Result`, `fail` stops with an error, and `catch` handles it.
export record IoResult e a
    # The action, giving the result.
    run~Io (Result e a)

# What `bind` does with the result of the first action: on `Ok x`, the
# action `k x`; on an error, nothing more.
fn on_ok k r -> s : k~(a -> IoResult e b), r~Result e a, s~Io (Result e b)
    match r
        Ok x  -> (k x).run
        Err e -> monad.pure (Err e)

# `bind` then `on_ok h`, at one result: what `assoc` needs at each.
lemma on_ok_assoc k h : k~(a -> IoResult e b), h~(b -> IoResult e c)
    ensures forall r : r~Result e a, monad.bind (on_ok k r) (on_ok h) == on_ok (\x -> IoResult (monad.bind (k x).run (on_ok h))) r
    proof
        match r
            Ok _  -> auto
            Err e -> have monad.Monad.left_id (Err e) (on_ok h)

# `pure x` gives `Ok x`; `map2 g mx my` runs `mx`, then, if it gave
# `Ok x`, `my`, and if that gave `Ok y`, gives `Ok (g x y)`; the first
# error stops it.
instance Applicative (IoResult e)
    fn pure x
        IoResult (monad.pure (Ok x))
    fn map2 g mx my
        bind mx (\x -> bind my (\y -> pure (g x y)))
    # A loop of `bind`s, stopping at the first error.
    fn traverse g xs -> r : Seq s, g~(Seq.Elem s -> IoResult e b), xs~s, r~IoResult e (List b), r == monad.walk g xs []
        monad.walk g xs []
    lemma traverse_nil g xs
        proof
            have monad.walk_def g xs
    lemma traverse_cons g xs x rest
        proof
            have traverse g rest == monad.walk g rest []
            have monad.walk_cons g xs x rest
    lemma map2_pure g x y mx my
        proof
            have monad.map2_pure_bind g x y mx my
    lemma map2_pure_left g x my
        proof
            have monad.map2_pure_left_bind g x my
            have on_ok_pure (\y -> g x y) my
            have bind_ext my.run (on_ok (\y -> pure (g x y))) (pure_ok (\y -> g x y))
    lemma map2_pure_right g mx y
        proof
            have monad.map2_pure_right_bind g mx y
            have on_ok_pure (\x -> g x y) mx
            have bind_ext mx.run (on_ok (\x -> pure (g x y))) (pure_ok (\x -> g x y))
    lemma map2_assoc g h mx my mz
        proof
            have monad.map2_assoc_bind g h mx my mz

# `bind mx k` runs `mx`, then, if it gave `Ok x`, `k x`, and if it gave an
# error, stops with it.
instance Monad (IoResult e)
    fn bind mx k
        IoResult (monad.bind mx.run (on_ok k))
    lemma left_id x k
        proof
            have monad.Monad.left_id (Ok x) (on_ok k)
    lemma right_id mx
        proof
            have monad.Monad.right_id mx.run
    lemma assoc mx k h
        proof
            have monad.Monad.assoc mx.run (on_ok k) (on_ok h)
            have on_ok_assoc k h
            have bind_ext mx.run (\r -> monad.bind (on_ok k r) (on_ok h)) (on_ok (\x -> IoResult (monad.bind (k x).run (on_ok h))))

# `on_ok` of `pure` after `g` is `pure_ok g`, at every result (`mx`'s type
# tells the types).
lemma on_ok_pure g mx : g~(a -> b), mx~IoResult e a
    ensures forall r : r~Result e a, on_ok (\x -> monad.pure (g x)) r == pure_ok g r
    proof
        match r
            Ok _  -> auto
            Err _ -> auto

# `g` applied to a result that isn't an error.
fn map_ok g r -> s : g~(a -> b), r~Result e a, s~Result e b
    match r
        Ok x  -> Ok (g x)
        Err e -> Err e

# `fmap`'s continuation, at `Io`.
fn pure_ok g r -> s : g~(a -> b), r~Result e a, s~Io (Result e b)
    monad.pure (map_ok g r)

lemma pure_ok_id mx : mx~IoResult e a
    ensures forall r : r~Result e a, pure_ok (\x -> x) r == monad.pure r
    proof
        match r
            Ok _  -> auto
            Err _ -> auto

lemma pure_ok_comp g h mx : g~(b -> c), h~(a -> b), mx~IoResult e a
    ensures forall r : r~Result e a, pure_ok (\x -> g (h x)) r == monad.bind (pure_ok h r) (pure_ok g)
    proof
        have monad.Monad.left_id (map_ok h r) (pure_ok g)
        match r
            Ok _  -> auto
            Err _ -> auto

# `g` applied to what the action gives, if it isn't an error.
instance Functor (IoResult e)
    fn fmap g mx
        IoResult (monad.bind mx.run (pure_ok g))
    lemma fmap_id mx
        proof
            have pure_ok_id mx
            have bind_ext mx.run (pure_ok (\x -> x)) (\x -> monad.pure x)
            have monad.Monad.right_id mx.run
    lemma fmap_comp g h mx
        proof
            have monad.Monad.assoc mx.run (pure_ok h) (pure_ok g)
            have pure_ok_comp g h mx
            have bind_ext mx.run (pure_ok (\x -> g (h x))) (\r -> monad.bind (pure_ok h r) (pure_ok g))

# The action `act`, which never fails, as one that may.
export fn lift act -> r : act~Io a, r~IoResult e a
    IoResult (fmap Ok act)

# The action that does nothing and stops with the error `err`.
export fn fail err -> r : err~e, r~IoResult e a
    IoResult (monad.pure (Err err))

# The action that does nothing and gives `r`'s value, or stops with its
# error.
export fn from r -> m : r~Result e a, m~IoResult e a
    IoResult (monad.pure r)

# Runs `mx`; if it stops with an error `e`, then runs `h e`.
export fn catch mx h -> r : mx~IoResult e a, h~(e -> Io a), r~Io a
    monad.bind mx.run (handle h)

# `catch`'s continuation.
fn handle h r -> s : h~(e -> Io a), r~Result e a, s~Io a
    match r
        Ok x  -> monad.pure x
        Err e -> h e
