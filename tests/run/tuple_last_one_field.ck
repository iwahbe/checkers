module tuple_last_one_field

# A tuple whose last component is a type stored as its one field, that
# field a tuple, is laid out flat at run time: `(1, Pair (2, 3))` is the
# words of `(1, 2, 3)`. It is still shown as its type says, the last
# component by its own type, a hand-written `Debug` given the whole value.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (Debug, debug)

record Pair
    both~(Int, Int)

instance Debug Pair
    fn debug p
        let (a, b) = p.both
        "<" ++ Debug.debug a ++ " " ++ Debug.debug b ++ ">"

record Box a
    inner~a

fn shown x -> s : x~a, s~String
    debug x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        let n = len args
        terminal.print_line (debug (1, Pair (n, 3))) t
        terminal.print_line (debug (1, Pair (2, 3))) t
        terminal.print_line (shown (1, Pair (n, 3))) t
        terminal.print_line (debug (1, Box (n, 3))) t
        terminal.print_line (debug (1, Box (Box (n, 3)))) t
        terminal.print_line (shown (1, Box (n, Box (3, 4)))) t
        pure Success

lemma debug_box_in_tuple
    ensures debug (1, Box (2, 3)) == "(1, Box (2, 3))"
lemma debug_pair_in_tuple
    ensures debug (1, Pair (2, 3)) == "(1, <2 3>)"
