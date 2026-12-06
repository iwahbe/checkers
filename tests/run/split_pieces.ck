module split_pieces

# `split` cuts pieces in the input's own type: strings of a string, arrays
# of an array, lists of a list, views of a view.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.array

check split (\c -> c == c'\n') "ab\ncd" == ["ab", "cd"]
check split (\c -> c == c'\n') "€\n" == ["€", ""]
check split (\x -> x == 10) b"a\nb" == [b"a", b"b"]
check split (\x -> x == 0) (array.from_list [1, 0, 2]) == [array.from_list [1], array.from_list [2]]
check split (\x -> x == 0) [1, 0, 2, 3] == [[1], [2, 3]]
check split (\c -> c == c',') "" == [""]
check split (\c -> c == c',') ",a," == ["", "a", ""]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let text = "ab,,c€," ++ debug (len args)
        terminal.print_line (debug (split (\c -> c == c',') text)) term
        terminal.print_line (debug (split (\x -> x == 0) (array.from_list [1, 0, len args, 3]))) term
        terminal.print_line (debug (split (\x -> x == 0) [len args, 1, 0, 2])) term
        terminal.print_line (debug (split (\c -> c == c',') (View text 4))) term
        pure Success
