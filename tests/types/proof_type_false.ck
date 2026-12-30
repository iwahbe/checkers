module proof_type_false

# A proof passes only for a proof of what it implies, wherever it has been.

import std.collection.list
import std.string (debug)

export record Box a
    x~a

lemma zero n : n~Nat
    ensures n + 0 == n

lemma pos n : n~Nat, n > 0
    ensures n >= 1

lemma ex n : n~Nat
    ensures forall k : k~Nat, k + n >= n

partial fn spin x -> r : x~Unit, r~a
    spin x

fn ident x -> r : x~a, r~a
    x

fn feed x f -> r : x~a, f~(a -> b), r~b
    f x

lemma by_other n : n~Nat
    ensures n == n + 1
    proof
        zero n

lemma by_let n : n~Nat
    ensures n == n + 1
    proof
        let p = zero n
        p

lemma by_auto n : n~Nat
    ensures n == n + 1
    proof
        let p = auto
        p

lemma by_lemma_value n : n~Nat
    ensures n == n + 1
    proof
        zero

lemma by_generic n : n~Nat
    ensures n == n + 1
    proof
        ident (zero n)

lemma by_partial n : n~Nat
    ensures n == n + 1
    proof
        spin ()

lemma by_list n : n~Nat
    ensures n == n + 1
    proof
        match [zero n]
            p :: _ -> p
            []     -> auto

lemma by_empty_list n : n~Nat
    ensures n == n + 1
    proof
        match []
            p :: _ -> p
            []     -> zero n

lemma by_option n : n~Nat
    ensures n == n + 1
    proof
        match Some (zero n)
            Some p -> p
            None   -> auto

lemma by_tuple n : n~Nat
    ensures n == n + 1
    proof
        let (p, _) = (zero n, 3)
        p

lemma by_record n : n~Nat
    ensures n == n + 1
    proof
        let b = Box (zero n)
        b.x

lemma by_lambda n : n~Nat
    ensures n == n + 1
    proof
        let f = \p -> p
        f (zero n)

lemma by_lambda_auto n : n~Nat
    ensures n == n + 1
    proof
        (\p -> p) (auto)

lemma by_unused_lambda n : n~Nat
    ensures n == n + 1
    proof
        let f = \m -> auto
        zero n

lemma by_parameter n : n~Nat
    ensures n == n + 1
    proof
        feed (zero n) (\p -> p)

lemma by_function n : n~Nat
    ensures n == n + 1
    proof
        match [\m -> zero m, \m -> pos (m + 1)]
            f :: _ -> f n
            []     -> auto

lemma by_forall n : n~Nat
    ensures forall k : k~Nat, k + n > n
    proof
        ex n

# What holds in a branch doesn't outside it.
lemma by_if n : n~Nat
    ensures n >= 1
    proof
        let p = if n > 0 then pos n else zero n
        p

lemma by_match n : n~Nat
    ensures n >= 1
    proof
        let p = match n
            0 -> zero n
            _ -> pos n
        p

lemma by_unmet n : n~Nat
    ensures n >= 1
    proof
        pos n

lemma by_unmet_value n : n~Nat
    ensures n >= 1
    proof
        let f = pos
        f n

lemma by_unmet_map n : n~Nat
    ensures n >= 1
    proof
        match list.map pos [n]
            p :: _ -> p
            []     -> auto

lemma by_have n : n~Nat
    ensures n == n + 1
    proof
        let p = zero n
        have p

lemma by_have_auto n : n~Nat
    ensures n == n + 1
    proof
        have auto

# Two proofs are equal whatever they prove, which says nothing of it.
lemma by_equal n m : n~Nat, m~Nat
    ensures n == m
    proof
        have zero n == zero m

lemma by_debug n : n~Nat
    ensures n == n + 1
    proof
        have debug (zero n) == ""

lemma by_size n : n~Nat
    ensures n == n + 1
    proof
        have size (zero n) < size (zero n)

lemma by_matched n : n~Nat
    ensures n == n + 1
    proof
        match zero n
            _ -> auto

lemma by_unit_pattern n : n~Nat
    ensures n == n + 1
    proof
        match zero n
            () -> auto

lemma by_unit n : n~Nat
    ensures n == n
    proof
        ()

# Nor is a proof a `Unit`.
fn unit n -> r : n~Nat, r~Unit
    zero n

fn units n -> r : n~Nat, r~List Unit
    [zero n]

fn outside n -> r : n~Nat, r~Nat
    let p = auto
    n

fn compared n -> r : n~Nat, r~Bool
    zero n == zero n
