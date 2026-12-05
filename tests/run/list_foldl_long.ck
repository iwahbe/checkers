module list_foldl_long

# `list.foldl` is a loop: over a million elements of a list, an array and a
# string it runs in constant stack.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.string (debug)
import std.array
import std.list
import std.hint (blackbox)

fn line n term : n~Int, term~Term
    terminal.print_line (debug n) term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        let n = blackbox 1000000
        let xs = array.repeat n 1
        line (list.foldl (\acc x -> acc + x) 0 xs) term
        line (list.foldl (\acc x -> acc + x) 0 (array.to_list xs)) term
        line (list.foldl (\acc c -> acc + 1) 0 (string.from_chars (array.to_list (array.repeat n c'a')))) term
        pure Success
