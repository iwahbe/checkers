module main_without_do

# `main` written as before actions: its result is `ExitCode`, not an
# action, and its lines are actions no `do` block runs.

import std.system (System, ExitCode, Success)
import std.terminal

export fn main args sys -> code : args~List Bytes, sys~System, code~ExitCode
    terminal.print_line "hello" sys.term
    Success
