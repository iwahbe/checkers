module power

# A call with a known argument gets a copy of its function for it (SPEC
# §8.9); `if` on the known value picks its branch, and recursion whose
# `decreasing` measure the known values compute unrolls: `power 3 x` is
# `x * (x * (x * 1))`.

import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files (IoError)

fn power n x -> y : n~Nat, x~Int, y~Int
    decreasing n
    if n == 0 then 1 else x * power (n - 1) x

fn cube x -> y : x~Int, y~Int
    power 3 x

# An argument known only at run time is computed once, before the call.
fn square_of_sum a b -> y : a~Int, b~Int, y~Int
    power 2 (a + b)

# Known values may be computed: `2 + 1` is 3 here.
fn from_let x -> y : x~Int, y~Int
    let k = 2 + 1
    power k x

# An action's result in a runtime argument: the line is read once, first.
partial fn read_and_square term -> y : term~Term, y~Io Int
    do
        l <- terminal.read_line term
        pure (power 2 (line_value l))

fn line_value l -> n : l~Result IoError (Option Bytes), n~Int
    match l
        Ok (Some _) -> 7
        _           -> 0

lemma cube_of_two
    ensures cube 2 == 8
lemma square_of_sum_adds_first
    ensures square_of_sum 1 2 == 9
