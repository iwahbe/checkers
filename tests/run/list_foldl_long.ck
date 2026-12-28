module list_foldl_long

# `list.foldl` is a loop: over a million elements of a list, an array and a
# string it runs in constant stack.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.string
import std.string (debug)
import std.collection.array
import std.collection.list
import std.hint (blackbox)

fn line n term : n~Int, term~Term
    terminal.print_line (debug n) term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        let n = blackbox 1000000
        let xs = array.repeat n 1
        line (list.foldl (\acc x -> acc + x) 0 xs) term
        line (list.foldl (\acc x -> acc + x) 0 (list.from xs)) term
        line (list.foldl (\acc c -> acc + 1) 0 (string.from_chars (list.from (array.repeat n c'a')))) term
        pure Success
