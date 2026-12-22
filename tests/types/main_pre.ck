# The runtime can't prove a precondition of `fn main` (E0366, #668).
module main_pre

import std.system (System, ExitCode, Success)
import std.io (Io)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode, args != []
    pure Success
