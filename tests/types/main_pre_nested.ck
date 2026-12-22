# An alias of a refinement is a refinement (E0366, #668).
module main_pre_nested

import std.system (System, ExitCode, Success)
import std.io (Io)

type Some = a~List Bytes, a != []

type Named = a~Some

export fn main args sys -> code : args~Named, sys~System, code~Io ExitCode
    pure Success
