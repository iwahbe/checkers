module class_default_qualified

# In a default, `C.f` at the class's parameter is the instance's own
# function, as `f` is; at another type it goes through the dictionary.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

class Size s
    fn size x -> n : x~s, n~Nat
    fn doubled x -> n : x~s, n~Nat
        Size.size x + size x
    fn with_int x -> n : x~s, n~Nat
        size x + Size.size 7

instance Size Int
    fn size n
        2
    fn with_int n
        0

instance Size Bool
    fn size b
        1

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let shown = [doubled 7, doubled True, with_int True]
        terminal.print_line (debug shown) sys.term
        pure Success
