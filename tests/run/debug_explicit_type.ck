module debug_explicit_type

# A type given explicitly is shown as it says: a `String` and a `Bytes` are
# both bytes, but show as text and as numbers.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.collection.list
import std.terminal
import std.string (debug)
import std.string

fn shown t x -> s : t~Type, x~t, s~String
    debug x

fn shown_ghost t x -> s : t~ghost Type, x~t, s~String
    debug x

fn relay t x -> s : t~Type, x~t, s~String
    shown t x

export fn main args sys -> r : args~List Bytes, sys~System, r~Io ExitCode
    do
        terminal.print_line (shown String "hi") sys.term
        terminal.print_line (shown Bytes b"hi") sys.term
        terminal.print_line (shown_ghost String "hi") sys.term
        terminal.print_line (relay (List String) ["hi"]) sys.term
        terminal.print_line (string.join ", " (list.map (shown String) ["a", "b"])) sys.term
        pure Success
