module closed_lambda

# A lambda that captures nothing, written in a function's code, is a known
# value: its closure is laid out in the program, and running the code
# allocates nothing. `closed` chooses its result when it runs
# (`blackbox`), so it returns a closure, rather than taking `x` too.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn closed b -> f : b~Bool, f~(Int -> Int)
    if blackbox b then \x -> x + 1 else \x -> x + 2

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug ((closed True) 3)) sys.term
        terminal.print_line (debug ((closed False) 3)) sys.term
        pure Success
