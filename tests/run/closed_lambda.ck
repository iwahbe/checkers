module closed_lambda

# A lambda that captures nothing, written in a function's code, is a known
# value: its closure is laid out in the program, and running the code
# allocates nothing.

import std.system (System, ExitCode)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn closed b -> f : b~Bool, f~(Int -> Int)
    if b then \x -> x + 1 else \x -> x + 2

export fn main args sys -> code : args~List String, sys~System, code~ExitCode
    terminal.print_line (debug ((closed (blackbox True)) 3)) sys.term
    terminal.print_line (debug ((closed (blackbox False)) 3)) sys.term
    Success
