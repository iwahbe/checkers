module desc_dict_checked_later

# An instance's function that builds another instance's dictionary, checked
# before that instance's functions, is given the descriptors the dictionary
# keeps: `twice` builds `Name (Wrap e)`'s, which keeps `e`'s, so the
# `String` in `Wrap "s" 1` shows as text, not as bytes.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

class Name f
    fn name x -> r : x~f Int, r~String

fn named_twice x -> r : Name f, x~f Int, r~String
    name x ++ " " ++ name x

class Twice f
    fn twice x -> r : x~f Int, r~String

record Wrap e a
    tag~e
    val~a

instance Twice (Wrap e)
    fn twice x
        named_twice x

instance Name (Wrap e)
    fn name x
        debug x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (twice (Wrap "s" 1)) sys.term
        pure Success
