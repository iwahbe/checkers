module class_default

# A class's function with a body is a default: an instance that leaves
# the function out takes it, and one that writes it overrides it.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

class Shape s
    fn sides x -> n : x~s, n~Nat
    fn is_polygon x -> b : x~s, b~Bool
        sides x >= 3

enum Square
    Square

enum Line
    Line

instance Shape Square
    fn sides x
        4

instance Shape Line
    fn sides x
        1
    fn is_polygon x
        False

fn polygon x -> b : Shape s, x~s, b~Bool
    is_polygon x

lemma default_used_by_square
    ensures is_polygon Square
lemma override_used_by_line
    ensures not (is_polygon Line)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (polygon Square) ++ " " ++ debug (polygon Line)) sys.term
        pure Success
