module use

import std.collection.array
import putlib

# Reads another element.
lemma reads xs : xs~Array Int, len xs > 5
    ensures (putlib.put xs 2 9)[4] == xs[4]

# Through a `let`.
lemma by_let xs k : xs~Array Int, len xs > 5, k~Nat, k < len xs, k != 2
    let ys = putlib.put xs 2 9
    ensures ys[k] == xs[k]

# Two calls, one of the other's result.
lemma twice xs : xs~Array Int, len xs > 5
    ensures (putlib.put (putlib.put xs 2 9) 3 8)[4] == xs[4]

# Arrays equal by their elements.
lemma same xs : xs~Array Int, len xs > 5
    ensures putlib.put xs 2 xs[2] == xs

# The result named by an equation only.
lemma by_equation xs ys : xs~Array Int, ys~Array Int, len xs > 5, ys == putlib.put xs 2 9
    ensures ys[4] == xs[4]

# Read from the argument's side.
lemma from_argument xs zs : xs~Array Int, zs~Array Int, len xs > 5, len zs > 5, putlib.put xs 2 9 == zs
    ensures xs[4] == zs[4]
lemma other_side xs ys : xs~Array Int, ys~Array Int, len xs > 5, len ys == len xs, putlib.put xs 2 9 == putlib.put ys 2 9
    ensures xs[4] == ys[4]

# Inside a function the prover unfolds.
fn both xs -> r : xs~Array Int, len xs > 5, r~Int
    (putlib.put xs 2 9)[4]
lemma unfolds xs : xs~Array Int, len xs > 5
    ensures both xs == xs[4]

# At a value under a conclusion's own forall.
lemma all_kept xs : xs~Array Int, len xs > 5
    ensures forall k : k~Nat, k < len xs, k != 2, (putlib.put xs 2 9)[k] == xs[k]
