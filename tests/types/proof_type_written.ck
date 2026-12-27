module proof_type_written

# No program writes the type of a proof.

import std.core

lemma zero n : n~Nat
    ensures n + 0 == n

fn bare n -> r : n~Nat, r~Proof (n + 0 == n)
    zero n

fn qualified n -> r : n~Nat, r~core.Proof
    zero n

fn constructor n -> r : n~Nat, r~Nat
    match zero n
        Proved -> 3
