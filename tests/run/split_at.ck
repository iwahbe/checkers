module split_at

# `split_at n xs` cuts the first `n` elements from the rest, in the
# sequence's own pieces; `n` is at most its length. `at_least` tells,
# walking at most `n` elements. `take`, `drop` and the `_while` functions
# are built on `split_at`.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.array

# A sequence of one's own, taking the defaults: its pieces are views.
export record Ints
    items~List Int

instance Seq Ints
    type Elem = Int
    fn uncons w
        match w.items
            []        -> None
            x :: rest -> Some (x, Ints rest)

lemma split_at_holds
    ensures split_at 2 [1, 2, 3] == ([1, 2], [3])
lemma split_at_2
    ensures split_at 2 [1, 2] == ([1, 2], [])
lemma split_at_3
    ensures split_at 0 [1, 2] == ([], [1, 2])
lemma split_at_4
    ensures split_at 1 "€x" == ("€", "x")
lemma split_at_5
    ensures split_at 2 b"abc" == (b"ab", b"c")
lemma split_at_view
    ensures split_at 1 (View "abc" 2) == (View "abc" 1, View "bc" 1)
lemma split_at_ints_view
    ensures split_at 1 (Ints [7, 8]) == (View (Ints [7, 8]) 1, Ints [8])
lemma take_holds
    ensures take 2 "abc" == "ab"
lemma drop_holds
    ensures drop 2 "abc" == "c"
lemma at_least_holds
    ensures at_least 2 [1, 2]
lemma at_least_2
    ensures not (at_least 3 [1, 2])
lemma at_least_view
    ensures at_least 1 (View "abc" 1)
lemma at_least_view_2
    ensures not (at_least 2 (View "abc" 1))
lemma at_least_ints
    ensures not (at_least 3 (Ints [7, 8]))
lemma split_while_holds
    ensures split_while (\c -> c != c' ') "ab cd" == ("ab", " cd")
lemma take_while_holds
    ensures take_while (\x -> x > 0) [1, 2, 0, 3] == [1, 2]
lemma drop_while_holds
    ensures drop_while (\x -> x > 0) [1, 2, 0, 3] == [0, 3]
lemma take_while_2
    ensures take_while (\x -> x > 0) [1, 2] == [1, 2]

# The first three, or all of them if there are fewer.
fn first_three xs -> r : Seq s, xs~s, r~Seq.Piece s
    if at_least 3 xs then take 3 xs else take (count xs 0) xs

# How many elements, walking them all.
fn count xs n -> r : Seq s, xs~s, n~Nat, r~Nat, r == n + Seq.len xs
    have Seq.len_uncons xs
    match xs
        []        -> n
        _ :: rest -> count rest (n + 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let n = len args
        terminal.print_line (debug (first_three "a€bc")) term
        terminal.print_line (debug (first_three [n, 1])) term
        terminal.print_line (debug (first_three (array.from [4, 5, 6, n]))) term
        terminal.print_line (debug (first_three (Ints [7, 8, 9, n]))) term
        terminal.print_line (debug (split_while (\x -> x < 2) (View [n, 1, 2, 3] 3))) term
        pure Success
