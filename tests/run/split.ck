module split

# `split` cuts any `Seq` into pieces sharing its storage.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.list

lemma list_map_from
    ensures list.map list.from (list.from (split (\c -> c == c'\n') "ab\n\ncd")) == [[c'a', c'b'], [], [c'c', c'd']]
lemma list_map_from_split
    ensures list.map list.from (list.from (split (\c -> c == c'\n') "€\n")) == [[c'€'], []]
lemma list_map_from_2
    ensures list.map list.from (list.from (split (\x -> x == 0) [1, 0, 2, 3])) == [[1], [2, 3]]
lemma list_map_from_3
    ensures list.map list.from (list.from (split (\x -> x == 10) b"a\nb")) == [[97], [98]]
lemma list_map_from_4
    ensures list.map list.from (list.from (split (\c -> c == c',') "")) == [[]]
lemma list_map_from_5
    ensures list.map list.from (list.from (split (\c -> c == c',') ",a,")) == [[], [c'a'], []]
lemma list_map_from_6
    ensures list.map list.from (list.from (split (\c -> c == c',') "abc")) == [[c'a', c'b', c'c']]

# A view's length is at most its count, and its sequence's.
lemma seq_len_view
    ensures Seq.len (View "abc" 1) == 1
lemma seq_len_view_2
    ensures Seq.len (View "€x" 1) == 1
lemma seq_len_view_3
    ensures Seq.len (View "ab" 5) == 2
lemma list_map_seq
    ensures list.map Seq.len (list.from (split (\c -> c == c',') (View "a€,,b" 5))) == [2, 0, 1]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let text = "ab,,c€," ++ debug (len args)
        terminal.print_line (debug (list.map list.from (list.from (split (\c -> c == c',') text)))) term
        pure Success
