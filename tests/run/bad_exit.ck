module bad_exit

# An exit code proved only from an `admit` is checked when `main` returns
# it (§13.3).

import std.system (System, ExitCode, Failure)
import std.io (Io)

lemma code n : n~Nat
    ensures n < 256
    proof
        admit

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        have code 300
        pure (Failure 300)
