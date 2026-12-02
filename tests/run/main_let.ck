module main_let

# An exported `main` declared with `let`, its value a function that a call
# computes (#668).

import std.system (System, ExitCode)
import std.io (Io)
import std.list
import std.terminal
import std.string (debug)

fn greet args sys -> code : args~List String, sys~System, code~Io ExitCode
    do
        terminal.print_line ("arguments: " ++ debug (list.length args)) sys.term
        pure (Failure 3)

fn entry n -> f : n~Nat, f~(List String -> System -> Io ExitCode)
    greet

export let main = entry 0
