# A behaviour waiting for standard input doesn't hold its thread (#607): the
# reader is scheduled first, yet `ping` is printed while it waits, and the
# input it waits for is only written once `ping` has been seen.
module stdin_reader

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.cown
import std.cown (Cown, Sched)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, sched } = sys
    do
        a <- cown.new 0 sched
        b <- cown.new 0 sched
        when x = a using sched
            do
                line <- terminal.read_line term
                match line
                    Ok (Some l) ->
                        do
                            terminal.write "got " term
                            terminal.write_bytes l term
                            terminal.write "\n" term
                    Ok None     -> terminal.print_line "end of input" term
                    Err e       -> terminal.print_line ("read failed: " ++ files.describe e) term
                pure x
        when y = b using sched
            do
                terminal.print_line "ping" term
                pure y
        pure Success
