module residual_reported

# The check that every operation on values known when compiling is computed
# then: with folding turned off (`CHECKERS_NO_FOLD=1`, which exists to test
# the check), `21 * 2` is left to run, and the check reports it as a compiler
# bug. The program doesn't run. The condition depends on the program's
# arguments, so it isn't always true.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (if len args + 21 * 2 == 42 then "no arguments" else "arguments") sys.term
        pure Success
