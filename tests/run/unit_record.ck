module unit_record

# `()` is `std.core`'s `record Unit`, which has no fields: written either
# way as a type, a value and a pattern. A record with no fields is one word,
# as `()` is, and is shown by its own name; `Unit`'s value is shown as `()`.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

record Empty

fn same u -> r : u~Unit, r~()
    match u
        Unit -> ()

fn either u -> n : u~(), n~Nat
    match u
        () -> 1

fn shown v -> s : v~a, s~String
    debug v

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (same ())) sys.term
        terminal.print_line (shown Unit) sys.term
        terminal.print_line (shown Empty) sys.term
        terminal.print_line (debug (len args, Empty, ())) sys.term
        pure Success

lemma unit_is_parens
    ensures same Unit == ()
lemma parens_pattern_matches_unit
    ensures either Unit == 1
lemma empty_record_shown
    ensures debug Empty == "Empty"
lemma unit_shown_as_parens
    ensures debug Unit == "()"
