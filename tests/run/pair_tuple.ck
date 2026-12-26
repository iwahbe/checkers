module pair_tuple

# A tuple is nested `Pair`s: `(1, 2, 3)` is `Pair 1 (Pair 2 3)`, written
# either way, as a value, a type and a pattern. Both are shown as tuples.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.list

class Over f
    fn over g x -> r : g~(a -> b), x~f a, r~f b

# `Pair e`, a type constructor of one parameter.
instance Over (Pair e)
    fn over g p
        Pair p.first (g p.second)

fn rest p -> r : p~(Int, Bool, String), r~Pair Bool String
    let (_, r) = p
    r

fn by_fields p -> n : p~Pair Int (Pair Int Int), n~Int
    p.first + p.second.first + p.second.second

fn by_pattern p -> n : p~(Int, Int, Int), n~Int
    match p
        Pair a (Pair b c) -> a + b + c

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        let n = len args
        terminal.print_line (debug (Pair n (Pair True "a"))) t
        terminal.print_line (debug (rest (n, True, "a"))) t
        terminal.print_line (debug (over (\x -> x + 1) (n, 2))) t
        terminal.print_line (debug (Pair n [2])) t
        terminal.print_line (debug (by_fields (n, 2, 3) + by_pattern (Pair n (Pair 2 3)))) t
        terminal.print_line (debug (list.map (Pair n) [True, False])) t
        pure Success

lemma pairs_are_tuples
    ensures Pair 1 (Pair 2 3) == (1, 2, 3)
lemma nested_tuple_flattens
    ensures (1, (2, 3)) == (1, 2, 3)
lemma rest_drops_first
    ensures rest (1, True, "a") == (True, "a")
lemma over_maps_second
    ensures over (\x -> x * 2) (Pair "k" 4) == ("k", 8)
lemma fields_match_pattern
    ensures by_fields (1, 2, 3) == by_pattern (1, 2, 3)
lemma debug_shows_tuple
    ensures debug (Pair 1 (Pair 2 3)) == "(1, 2, 3)"
