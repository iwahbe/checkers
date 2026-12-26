module class_type_default_names

# A class's default for a type that names another of its types, at run time:
# `Part` holds each instance's own `Item`.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

class Split s
    type Item = Int
    type Part = List Item
    fn part x -> r : x~s, r~Part

instance Split Int
    fn part x
        [x, -x]

instance Split Bool
    type Item = String
    fn part x
        [debug x]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        terminal.print_line (debug (part 3)) t
        terminal.print_line (debug (part True)) t
        pure Success
