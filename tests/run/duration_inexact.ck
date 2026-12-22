# A duration's rest in minutes or hours that no decimal writes exactly is
# cut off where a nanosecond is still more than the last place: 11 places
# for minutes, 13 for hours.
module duration_inexact

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.string (display)
import std.time (secs, Minutes, Seconds, Hours)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (display (secs 100) [Minutes]) sys.term
        terminal.print_line (display (secs 1) [Hours]) sys.term
        terminal.print_line (display (secs 100) [Minutes, Seconds]) sys.term
        pure Success
