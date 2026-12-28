module main_post

# A postcondition of `fn main` is allowed (#668).

import std.system (System, ExitCode, Failure)
import std.io (Io)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode, code == pure (Failure 4)
    pure (Failure 4)
