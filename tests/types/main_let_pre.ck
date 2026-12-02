# The runtime can't prove a precondition of `main` (E0366, #668).
module main_let_pre

import std.system (System, ExitCode)
import std.io (Io)

fn go args sys -> code : args~List String, sys~System, code~Io ExitCode, args != []
    pure Success

export let main = go
