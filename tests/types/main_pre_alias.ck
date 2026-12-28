# A parameter of `fn main` whose type is a refinement (E0366, #668).
module main_pre_alias

import std.system (System, ExitCode, Success)
import std.io (Io)

type Some = a~List Bytes, a != []

export fn main args sys -> code : args~Some, sys~System, code~Io ExitCode
    pure Success
