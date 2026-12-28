module type_eq_layout

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.array
import std.collection.list
import std.string (debug)

fn first_two xs -> r : Seq s, Seq.Elem s == U8, xs~s, r~Array (Seq.Elem s)
    match xs
        x :: y :: _ -> array.from [x, y]
        _           -> array.from []

export fn main args sys -> code
    do
        let System { term } = sys
        terminal.print_line (debug (first_two b"\x01\x02\x03")) term
        terminal.print_line (debug (first_two (list.from b"\x04\x05"))) term
        pure Success
