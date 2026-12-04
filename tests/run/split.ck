module split

# `split` cuts any `Seq` into pieces sharing its storage.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.list

fn to_list v -> r : Seq s, v~s, r~List (Seq.Elem s)
    match v
        []        -> []
        x :: rest -> x :: to_list rest

check list.map to_list (split (\c -> c == c'\n') "ab\n\ncd") == [[c'a', c'b'], [], [c'c', c'd']]
check list.map to_list (split (\c -> c == c'\n') "€\n") == [[c'€'], []]
check list.map to_list (split (\x -> x == 0) [1, 0, 2, 3]) == [[1], [2, 3]]
check list.map to_list (split (\x -> x == 10) b"a\nb") == [[97], [98]]
check list.map to_list (split (\c -> c == c',') "") == [[]]
check list.map to_list (split (\c -> c == c',') ",a,") == [[], [c'a'], []]
check list.map to_list (split (\c -> c == c',') "abc") == [[c'a', c'b', c'c']]

# A view's size is at most its count; a string's size is its bytes.
check Seq.size (View "abc" 1) == 1
check Seq.size (View "€x" 1) == 1
check Seq.size (View "ab" 5) == 2
check list.map Seq.size (split (\c -> c == c',') (View "a€,,b" 5)) == [2, 0, 1]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let text = "ab,,c€," ++ debug (len args)
        terminal.print_line (debug (list.map to_list (split (\c -> c == c',') text))) term
        pure Success
