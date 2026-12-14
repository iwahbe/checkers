# terminal.ck — standard input, output and error.
module std.terminal

import std.core (Option, Result, Unit)
import std.collection.array (Bytes)
import std.string (String)
import std.io (Io)
import std.files (IoError, File)

# The authority to use standard input, output and error; part of `System`.
export abstract enum Term

# Write `s` and a newline to standard output.
export fn print_line s term -> r : s~String, term~Term, r~Io Unit
    __builtin

# Write `s` and a newline to standard error.
export fn eprint_line s term -> r : s~String, term~Term, r~Io Unit
    __builtin

# Everything left on standard input.
export fn read_all term -> r : term~Term, r~Io (Result IoError Bytes)
    __builtin

# The next line of standard input: its bytes as they are, without the
# newline; `None` at the end, or the error if reading fails.
export fn read_line term -> r : term~Term, r~Io (Result IoError (Option Bytes))
    __builtin

# Write to standard output without adding a newline.
export fn write s term -> r : s~String, term~Term, r~Io Unit
    __builtin

# Write `b` to standard output.
export fn write_bytes b term -> r : b~Bytes, term~Term, r~Io Unit
    __builtin

# Write to standard error without adding a newline.
export fn ewrite s term -> r : s~String, term~Term, r~Io Unit
    __builtin

# Write `b` to standard error.
export fn ewrite_bytes b term -> r : b~Bytes, term~Term, r~Io Unit
    __builtin

# Standard input, output and error as files. Each run of the action gives
# a new handle; handles to one stream share its buffer with each other and with
# the functions above, and closing one closes the handle, not the stream.
export fn stdin term -> f : term~Term, f~Io File
    __builtin

# Standard output as a file (see `stdin`).
export fn stdout term -> f : term~Term, f~Io File
    __builtin

# Standard error as a file (see `stdin`).
export fn stderr term -> f : term~Term, f~Io File
    __builtin
