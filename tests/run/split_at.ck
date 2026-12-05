module split_at

# `split_at n xs` cuts the first `n` elements from the rest, in the
# sequence's own pieces; past the end, all of it is the piece. `take`,
# `drop` and `span` are built on it.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.array

# A sequence of one's own, taking the default: its pieces are views.
export record Ints
    items~List Int

instance Seq Ints
    type Elem = Int
    fn uncons w
        match w.items
            []        -> None
            x :: rest -> Some (x, Ints rest)

check split_at 2 [1, 2, 3] == ([1, 2], [3])
check split_at 5 [1, 2] == ([1, 2], [])
check split_at 0 [1, 2] == ([], [1, 2])
check split_at 1 "€x" == ("€", "x")
check split_at 9 "€x" == ("€x", "")
check split_at 2 b"abc" == (b"ab", b"c")
check split_at 4 b"abc" == (b"abc", b"")
check split_at 1 (View "abc" 2) == (View "abc" 1, View "bc" 1)
check split_at 5 (View "abc" 2) == (View "abc" 2, View "c" 0)
check split_at 1 (Ints [7, 8]) == (View (Ints [7, 8]) 1, Ints [8])
check split_at 3 (Ints [7, 8]) == (View (Ints [7, 8]) 2, Ints [])
check take 2 "abc" == "ab"
check drop 2 "abc" == "c"
check drop 4 [1, 2] == []
check span (\c -> c != c' ') "ab cd" == ("ab", " cd")
check span (\x -> x > 0) [1, 2] == ([1, 2], [])

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let n = len args
        terminal.print_line (debug (split_at (n + 1) "a€b")) term
        terminal.print_line (debug (split_at (n + 7) [1, 2, 3])) term
        terminal.print_line (debug (split_at (n + 2) (array.from_list [4, 5, 6]))) term
        terminal.print_line (debug (take (n + 1) (Ints [7, 8]))) term
        terminal.print_line (debug (drop (n + 1) (View "abcd" 3))) term
        pure Success
