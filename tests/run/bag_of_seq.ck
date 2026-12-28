module bag_of_seq

# `bag.of` takes any sequence: an array's, a string's or a set's elements
# count as a list's do, at run time and in proofs.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.bag
import std.collection.array
import std.collection.set

lemma bag_from_array
    ensures bag.of (array.from [1, 2, 2]) == bag.of [2, 1, 2]
lemma bag_from_string
    ensures bag.of "aba" == bag.of [c'b', c'a', c'a']
lemma bag_from_bytes
    ensures bag.count 98 (bag.of b"abb") == 2 and bag.count 2 (bag.of b"abb") == 0
lemma bag_from_set
    ensures bag.of (set.from [3, 1, 3]) == bag.of [1, 3]

# The prover knows it at any sequence, from its definition.
lemma twice xs : xs~Array Int, len xs == 2, xs[0] == 7, xs[1] == 7
    ensures bag.count 7 (bag.of xs) == 2

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        terminal.print_line (debug (bag.of (array.from [3, len args, 3]))) term
        terminal.print_line (debug (bag.of ("ba" ++ debug (len args)))) term
        pure Success
