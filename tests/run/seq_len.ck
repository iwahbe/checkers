module seq_len

# `Seq.len` counts elements: a string's characters, as the built-in `len`
# does; `len s.bytes` counts its bytes.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

lemma seq_len_string_chars
    ensures Seq.len "€x" == 2
lemma len_string_chars
    ensures len "€x" == 2
lemma bytes_len_utf8
    ensures len "€x".bytes == 4
lemma seq_len_list
    ensures Seq.len [1, 2, 3] == 3
lemma seq_len_bytes
    ensures Seq.len b"ab" == 2

fn letters s -> r : s~String, r~Nat
    Seq.len s

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        terminal.print_line (debug (letters ("é" ++ debug (len args)))) term
        pure Success
