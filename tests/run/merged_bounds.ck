module merged_bounds

# A function called from one place is put there (§14), and its parameters'
# bounds come with it: `sum_bytes`, called only by `picked`, adds `U8`s
# there with no check, though `picked` reads them from fields, whose types
# give no bounds. `picked` is called from two places, so it stays a
# function of its own.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.terminal (Term)
import std.hint (blackbox)

record Quad
    on~Bool
    a~U8
    b~U8
    c~U8
    d~U8

fn sum_bytes a b c d -> r : a~U8, b~U8, c~U8, d~U8, r~Nat
    (a + b) + (c + d) + (a + c) + (b + d)

fn picked q -> r : q~Quad, r~Nat
    if q.on then sum_bytes q.a q.b q.c q.d else 0

fn line n term -> r : n~Int, term~Term, r~Io Unit
    terminal.print_line (debug n) term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        # Given through `blackbox`, or the calls would be computed when compiling.
        line (picked (blackbox (Quad True 255 255 255 255))) sys.term
        line (picked (blackbox (Quad False 1 2 3 4))) sys.term
        pure Success
