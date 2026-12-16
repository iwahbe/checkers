module residual_over_applied

# The check that every operation on values known when compiling is computed
# then: with folding turned off (`CHECKERS_NO_FOLD=1`, which exists to test
# the check), `adder 3 x` is left to run, though `adder 3` is known, and the
# lemma reports_it_compiler
#     ensures reports it as a compiler bug. The program doesn't run. `adder` is
# recursive, so it isn't inlined.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)

fn adder n -> f : n~Nat, f~(Int -> Int)
    decreasing n
    if n == 0 then \x -> x else plus_one (adder (n - 1))

fn plus_one g -> f : g~(Int -> Int), f~(Int -> Int)
    \x -> g x + 1

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (adder 3 (len args))) sys.term
        pure Success
