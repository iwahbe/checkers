# A program for `checkers run`: prints its arguments and the threads it was
# given, and exits with 3 when it has arguments.
module run

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.terminal
import std.env
import std.string (debug)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, env = e } = sys
    do
        threads <- env.get b"CHECKERS_THREADS" e
        terminal.print_line (debug args ++ " " ++ debug threads) term
        pure (if args == [] then Success else Failure 3)
