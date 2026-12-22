module known_word_match

# A constant known at compile time whose value is a word, a constructor
# without fields, is that constructor: a `match` on it, once `is_none` is
# put in place of its call, takes its arm when compiling.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.terminal (Term)

fn nothing -> r : r~Option Int
    None

fn is_none x -> b : x~Option Int, b~Bool
    match x
        None   -> True
        Some _ -> False

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (is_none nothing)) sys.term
        pure Success
