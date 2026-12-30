# An `admit` put in a value, and used only through it: `--release` refuses it.
module admitted_value

import std.system (System, ExitCode, Success)
import std.io (Io)

lemma zero n : n~Nat
    ensures n + 0 == n

lemma below n : n~Nat
    ensures n < 10
    proof
        match [admit]
            p :: _ -> p

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    have below 3
    pure Success
