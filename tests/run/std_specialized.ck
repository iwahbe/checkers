module std_specialized

# A standard library function called with a value known when compiling is
# specialized on it: `at_least 2` and `take 2` get copies taking only the
# list. Called with every argument known, it is computed when compiling.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.list

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (if at_least 2 args then take 2 args else args)) sys.term
        terminal.print_line (debug (len [1, 2, 3])) sys.term
        pure Success
