# A variable named like an imported module hides it.
module shadowed_module

import std.system (System, ExitCode)
import std.proc
import std.io (Io)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { proc } = sys
    do
        r <- proc.exec b"true" [] proc
        match r
            Ok _  -> pure Success
            Err _ -> pure (Failure 1)
