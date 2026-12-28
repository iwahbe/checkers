# `proc.kill` ends a child that would otherwise run for a minute; the child
# must still be waited for, and its exit code says the signal ended it
# (128 + 9). Killing it again once it has been waited for does nothing.
module kill

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.proc
import std.proc (Streams, Spawned, Discard)
import std.terminal
import std.files
import std.string (debug)

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term, proc = p } = sys
        spawned <- proc.spawn b"sleep" [b"60"] (Streams Discard Discard Discard) p
        match spawned
            Err e                       ->
                do
                    terminal.print_line ("spawn failed: " ++ files.describe e) term
                    pure (Failure 1)
            Ok (Spawned child () () ()) ->
                do
                    (child, k) <- proc.killer child
                    proc.kill k
                    waited <- proc.wait child
                    match waited
                        Ok n  ->
                            do
                                proc.kill k
                                terminal.print_line ("exit " ++ debug n) term
                                pure Success
                        Err e ->
                            do
                                terminal.print_line ("wait failed: " ++ files.describe e) term
                                pure (Failure 1)
