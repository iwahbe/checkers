module os_write

# A file written at each path given as an argument: the path is the
# operating system's bytes, and what the operating system says to it is the
# result.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.files
import std.files (Fs)
import std.bytes
import std.terminal
import std.terminal (Term)

fn write_each paths fs term -> r : paths~List Bytes, fs~Fs, term~Term, r~Io Unit
    match paths
        []           -> pure ()
        path :: rest ->
            do
                wrote <- files.write path b"x" fs
                match wrote
                    Ok _  -> terminal.print_line (bytes.quote path ++ ": written") term
                    Err e -> terminal.print_line (bytes.quote path ++ ": " ++ files.describe e) term
                write_each rest fs term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        write_each args sys.fs sys.term
        pure Success
