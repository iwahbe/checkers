# `main` is a behaviour like any other (#610): when it waits, its thread runs
# the others. Here, on one thread, `main` waits for `cat` to echo what a
# behaviour scheduled before the wait writes to it. If `main` held its
# thread while waiting, that behaviour would never run.
module main_waits

import std.future
import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.terminal
import std.files
import std.files (File)
import std.string (debug)
import std.proc
import std.proc (Streams, Spawned, Pipe, Discard)

# Write a line to the file and close it.
fn send w -> r : w~File, r~Io Unit
    do
        (_, w) <- files.write_line "ping" w
        files.close w
        pure ()

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, proc = p, sched } = sys
    do
        spawned <- proc.spawn b"cat" [] (Streams Pipe Pipe Discard) p
        match spawned
            Err e                              ->
                do
                    terminal.print_line ("spawn failed: " ++ files.describe e) term
                    pure (Failure 1)
            Ok (Spawned child input output ()) ->
                do
                    future.fork sched (send input)
                    (line, output) <- files.read_line output
                    files.close output
                    proc.wait child
                    match line
                        Ok (Some l) ->
                            do
                                terminal.print_line ("main read: " ++ debug l) term
                                pure Success
                        _           ->
                            do
                                terminal.print_line "main read nothing" term
                                pure (Failure 1)
