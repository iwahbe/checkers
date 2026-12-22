module debug_own_clauses

# A type's own `Debug` for a type with class clauses in its header is given
# the clauses' dictionaries, wherever a value of the type is shown: by
# `debug` at the type, inside other values, through generic code, and when
# compiling (a constant, a lemma that runs).

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (Debug, debug)

record Box a : Ord a
    x~a

instance Debug (Box a)
    fn debug b
        if le b.x b.x then "<" ++ Debug.debug b.x ++ ">" else "?"

record Two a b : Ord a, Ord b
    x~a
    y~b

instance Debug (Two a b)
    fn debug t
        let x = if le t.x t.x then Debug.debug t.x else "?"
        let y = if le t.y t.y then Debug.debug t.y else "?"
        x ++ " & " ++ y

record Held a : Ord a
    box~Box a

let SHOWN = debug [Two 1 "f"]

fn shown x -> s : x~a, s~String
    debug x

fn boxed x -> s : Ord a, x~a, s~String
    shown (Box x)

fn shown_box b -> s : b~Box a, s~String
    shown [b]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        terminal.print_line (debug (Box 3)) t
        terminal.print_line (debug (Two 1 "a")) t
        terminal.print_line (debug [Box 1, Box 2]) t
        terminal.print_line (debug (Held (Box "b"))) t
        terminal.print_line (shown (Some (Two "c" 2))) t
        terminal.print_line (boxed 4) t
        terminal.print_line (shown_box (Box "d")) t
        terminal.print_line SHOWN t
        pure Success

lemma shown_nested_in_option
    ensures shown (Some (Two 5 "e")) == "Some (5 & \"e\")"
