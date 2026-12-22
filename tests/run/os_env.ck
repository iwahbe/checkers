module os_env

# An environment variable's value, by a name given as an argument: both are
# the operating system's bytes.

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.env

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    match args
        [name] ->
            do
                value <- env.get name sys.env
                terminal.print_line (debug value) sys.term
                pure Success
        _      -> pure (Failure 2)
