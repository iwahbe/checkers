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

check split_at 2 [1, 2, 3] == ([1, 2], [3])
check split_at 2 [1, 2] == ([1, 2], [])
check split_at 0 [1, 2] == ([], [1, 2])
check split_at 1 "€x" == ("€", "x")
check split_at 2 b"abc" == (b"ab", b"c")
check split_at 1 (View "abc" 2) == (View "abc" 1, View "bc" 1)
check split_at 1 (Ints [7, 8]) == (View (Ints [7, 8]) 1, Ints [8])
check take 2 "abc" == "ab"
check drop 2 "abc" == "c"
check at_least 2 [1, 2]
check not (at_least 3 [1, 2])
check at_least 1 (View "abc" 1)
check not (at_least 2 (View "abc" 1))
check not (at_least 3 (Ints [7, 8]))
check split_while (\c -> c != c' ') "ab cd" == ("ab", " cd")
check take_while (\x -> x > 0) [1, 2, 0, 3] == [1, 2]
check drop_while (\x -> x > 0) [1, 2, 0, 3] == [0, 3]
check take_while (\x -> x > 0) [1, 2] == [1, 2]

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
