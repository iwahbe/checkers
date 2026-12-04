module seq_len

# `Seq.len` counts elements: a string's characters, as the built-in `len`
# does; `len s.bytes` counts its bytes.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)

check Seq.len "€x" == 2
check len "€x" == 2
check len "€x".bytes == 4
check Seq.len [1, 2, 3] == 3
check Seq.len b"ab" == 2

fn letters s -> r : s~String, r~Nat
    Seq.len s

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        terminal.print_line (debug (letters ("é" ++ debug (len args)))) term
        pure Success
