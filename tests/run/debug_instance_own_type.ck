module debug_instance_own_type

# An instance's function shows values of a type variable of its own as
# their type says: called at its instance, and through a dictionary built
# when the program runs (`nest`'s recursion at a new type each time).

import std.collection.list
import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

enum Meters
    Meters m : m~Int

class Show t
    fn show_with a x -> s : a~u, x~t, s~String

instance Show Int
    fn show_with a x
        debug a ++ " " ++ debug x

instance Show (List t) : Show t
    fn show_with a x
        match x
            []     -> debug a
            y :: _ -> Show.show_with [a] y

fn nest n a x -> s : Show t, n~Nat, a~u, x~t, s~String
    decreasing n
    if n == 0
        Show.show_with (Some a) x
    else
        nest (n - 1) a [x]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        terminal.print_line (Show.show_with (Meters 3) 1) t
        terminal.print_line (nest (len args) (Meters 5) 2) t
        pure Success
