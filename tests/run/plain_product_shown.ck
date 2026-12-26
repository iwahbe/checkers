module plain_product_shown

# A plain product is laid out as a tuple is, and still shown by its own
# name: when compiling, and at run time by its type, its last field laid
# out in place too.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

record Two a b
    x~a
    y~b

fn shown v -> s : v~a, s~String
    debug v

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let n = len args
        terminal.print_line (debug (Two n (Two 2 3))) sys.term
        terminal.print_line (shown (Two n (Two 2 3))) sys.term
        terminal.print_line (debug (Two n (2, 3))) sys.term
        terminal.print_line (debug ((n, 2), Two 3 4)) sys.term
        pure Success

lemma debug_nested_product
    ensures debug (Two 1 (Two 2 3)) == "Two 1 (Two 2 3)"
lemma products_differ
    ensures Two 1 (Two 2 3) != Two 1 (Two 2 4)
