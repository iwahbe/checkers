module known_debug_own

# A constant shown by the type's own `Debug` is the text the program shows
# when it runs.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (Debug, debug)

record Meters
    m~Int

instance Debug Meters
    fn debug x
        "m"

let SHOWN = debug [Meters 1]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line SHOWN sys.term
        terminal.print_line (debug [Meters (len args + 1)]) sys.term
        pure Success
