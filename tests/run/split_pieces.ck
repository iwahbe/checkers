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

check list.from (split (\c -> c == c'\n') "ab\ncd") == ["ab", "cd"]
check list.from (split (\c -> c == c'\n') "€\n") == ["€", ""]
check list.from (split (\x -> x == 10) b"a\nb") == [b"a", b"b"]
check list.from (split (\x -> x == 0) (array.from [1, 0, 2])) == [array.from [1], array.from [2]]
check list.from (split (\x -> x == 0) [1, 0, 2, 3]) == [[1], [2, 3]]
check list.from (split (\c -> c == c',') "") == [""]
check list.from (split (\c -> c == c',') ",a,") == ["", "a", ""]
check len (split (\c -> c == c',') ",a,") == 3

# The fields of a line, as a sequence of strings.
fn fields line -> r : line~String, r~Split String
    split (\c -> c == c',') line

# The first piece, cut without cutting the others.
fn first_field line -> r : line~String, r~String
    match fields line
        field :: _ -> field
        []         -> line

check first_field "a,b,c" == "a" and first_field "" == ""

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
