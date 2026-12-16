module split_pieces

# `split` cuts pieces in the input's own type: strings of a string, arrays
# of an array, lists of a list, views of a view. They are a sequence of
# their own, cut as they are taken off: `k` separators give `k + 1`
# pieces, empty ones included, and `list.from` makes a list of them.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.array
import std.collection.list

lemma list_from_split
    ensures list.from (split (\c -> c == c'\n') "ab\ncd") == ["ab", "cd"]
lemma list_from_split_2
    ensures list.from (split (\c -> c == c'\n') "€\n") == ["€", ""]
lemma list_from_split_3
    ensures list.from (split (\x -> x == 10) b"a\nb") == [b"a", b"b"]
lemma list_from_split_array
    ensures list.from (split (\x -> x == 0) (array.from [1, 0, 2])) == [array.from [1], array.from [2]]
lemma list_from_split_4
    ensures list.from (split (\x -> x == 0) [1, 0, 2, 3]) == [[1], [2, 3]]
lemma list_from_split_5
    ensures list.from (split (\c -> c == c',') "") == [""]
lemma list_from_split_6
    ensures list.from (split (\c -> c == c',') ",a,") == ["", "a", ""]
lemma len_split
    ensures len (split (\c -> c == c',') ",a,") == 3

# The fields of a line, as a sequence of strings.
fn fields line -> r : line~String, r~Split String
    split (\c -> c == c',') line

# The first piece, cut without cutting the others.
fn first_field line -> r : line~String, r~String
    match fields line
        field :: _ -> field
        []         -> line

lemma first_field_holds
    ensures first_field "a,b,c" == "a" and first_field "" == ""

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let text = "ab,,c€," ++ debug (len args)
        terminal.print_line (debug (list.from (split (\c -> c == c',') text))) term
        terminal.print_line (debug (list.from (split (\x -> x == 0) (array.from [1, 0, len args, 3])))) term
        terminal.print_line (debug (list.from (split (\x -> x == 0) [len args, 1, 0, 2]))) term
        terminal.print_line (debug (list.from (split (\c -> c == c',') (View text 4)))) term
        terminal.print_line (first_field text) term
        pure Success
