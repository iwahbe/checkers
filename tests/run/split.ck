module split

# `split` cuts any `Seq` into pieces sharing its storage.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.list

lemma split_newlines
    ensures list.map list.from (list.from (split (\c -> c == c'\n') "ab\n\ncd")) == [[c'a', c'b'], [], [c'c', c'd']]
lemma split_multibyte
    ensures list.map list.from (list.from (split (\c -> c == c'\n') "€\n")) == [[c'€'], []]
lemma split_list
    ensures list.map list.from (list.from (split (\x -> x == 0) [1, 0, 2, 3])) == [[1], [2, 3]]
lemma split_bytes
    ensures list.map list.from (list.from (split (\x -> x == 10) b"a\nb")) == [[97], [98]]
lemma split_empty
    ensures list.map list.from (list.from (split (\c -> c == c',') "")) == [[]]
lemma split_separators_at_ends
    ensures list.map list.from (list.from (split (\c -> c == c',') ",a,")) == [[], [c'a'], []]
lemma split_without_separator
    ensures list.map list.from (list.from (split (\c -> c == c',') "abc")) == [[c'a', c'b', c'c']]

# A view's length is at most its count, and its sequence's.
lemma view_len_counts
    ensures Seq.len (View "abc" 1) == 1
lemma view_len_multibyte
    ensures Seq.len (View "€x" 1) == 1
lemma view_len_past_end
    ensures Seq.len (View "ab" 5) == 2
lemma split_view
    ensures list.map Seq.len (list.from (split (\c -> c == c',') (View "a€,,b" 5))) == [2, 0, 1]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let text = "ab,,c€," ++ debug (len args)
        terminal.print_line (debug (list.map list.from (list.from (split (\c -> c == c',') text)))) term
        pure Success
