module main_alias

# An alias without a predicate is no precondition of `main` (#668).

import std.system (System, ExitCode, Failure)
import std.io (Io)

type Args = a~List Bytes

export fn main args sys -> code : args~Args, sys~System, code~Io ExitCode
    pure (Failure 5)
