module big_comptime_distinct

# `Some 0` and `Some (2^68 + 2^63)`: different compile-time arguments, two
# generated functions.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)

fn wrap n -> o : n~Int, o~Option Int
    if n < 0 then None else Some n

fn total c xs -> n : c~comptime (Option Int), xs~List Int, n~Int
    match xs
        []        -> 0
        x :: rest ->
            match c
                Some k -> k + total c rest
                None   -> total c rest

export fn main args sys -> code : args~List String, sys~System, code~Io ExitCode
    do
        let xs = [len args, 2]
        terminal.print_line (debug (total (wrap 0) xs)) sys.term
        terminal.print_line (debug (total (wrap 304371277216207601664) xs)) sys.term
        pure Success
