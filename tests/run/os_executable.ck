module os_executable

# The last part of the running program's path, as the operating system has it.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.bytes
import std.terminal
import std.env

fn after_slash b i -> r : b~Bytes, i~Nat, i <= len b, r~Nat, r <= len b
    decreasing i
    if i == 0 then 0 else if b[i - 1] == '/' then i else after_slash b (i - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        exe <- env.executable sys.env
        match exe
            Some p -> terminal.print_line (debug (bytes.slice p (after_slash p (len p)) (len p))) sys.term
            None   -> terminal.print_line "unknown" sys.term
        pure Success
