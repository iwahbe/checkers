module os_exec

# A program and its arguments, passed on as they were given: what it writes.

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.proc
import std.files

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    match args
        program :: rest ->
            do
                ran <- proc.run program rest b"" sys.proc
                match ran
                    Ok o  -> terminal.print_line (debug o.stdout) sys.term
                    Err e -> terminal.print_line (files.describe e) sys.term
                pure Success
        []              -> pure (Failure 2)
