# Child processes (#611): `run` gives a child input and collects its output;
# `spawn` gives back a `File` for each stream asked for as a `Pipe`, and the
# checker makes the program close each and wait for the child.
module processes

import std.system (System, ExitCode, Success, Proc)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.files (IoError)
import std.proc
import std.proc (Streams, Spawned, Inherit, Pipe, Discard)
import std.bytes
import std.string (debug)
import std.string
import std.collection.list

partial fn show_run program args input p term -> r : program~String, args~List String, input~Bytes,
                                                     p~Proc, term~Term, r~Io Unit
    do
        ran <- proc.run (string.bytes program) (list.map string.bytes args) input p
        match ran
            Ok o  -> terminal.print_line ("code " ++ debug o.code ++ ", out " ++ bytes.quote o.stdout ++ ", err " ++ bytes.quote o.stderr) term
            Err e -> terminal.print_line ("can't run " ++ program ++ ": " ++ files.describe e) term

# A child that writes far more than a pipe holds, while its input is still
# being written: `run` reads and writes at once, so nothing stalls.
fn big n -> b : n~Nat, b~Bytes
    bytes.concat (blocks n)

fn blocks n -> bs : n~Nat, bs~List Bytes
    decreasing n
    if n == 0 then [] else b"0123456789abcdef" :: blocks (n - 1)

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, proc = p } = sys
    do
        show_run "tr" ["a-z", "A-Z"] b"shout\n" p term
        show_run "sh" ["-c", "echo out; echo err >&2; exit 3"] b"" p term
        show_run "no-such-program-checkers" [] b"" p term
        ran <- proc.run b"sh" [b"-c", b"cat; echo done >&2"] (big 16384) p
        match ran
            Ok o  -> terminal.print_line ("big: " ++ debug (len o.stdout) ++ " out, " ++ debug (len o.stderr) ++ " err") term
            Err e -> terminal.print_line (files.describe e) term
        # Both directions piped; standard error shared with this program.
        both <- proc.spawn b"sh" [b"-c", b"read x; echo got $x; echo to stderr >&2"] (Streams Pipe Pipe Inherit) p
        match both
            Ok (Spawned child to from ()) ->
                do
                    (_, to) <- files.write_line "hello" to
                    files.close to
                    (got, from) <- files.read_rest from
                    files.close from
                    waited <- proc.wait child
                    terminal.print_line (debug got ++ ", " ++ debug waited) term
            Err e                         -> terminal.print_line (files.describe e) term
        # Output discarded; only the exit code.
        discarded <- proc.spawn b"sh" [b"-c", b"echo nobody sees this; exit 5"] (Streams Discard Discard Discard) p
        match discarded
            Ok (Spawned child () () ()) ->
                do
                    waited <- proc.wait child
                    terminal.print_line ("discarded, " ++ debug waited) term
            Err e                       -> terminal.print_line (files.describe e) term
        # Output shared with this program, after what it has printed so far.
        inherited <- proc.spawn b"echo" [b"inherited"] (Streams Inherit Inherit Inherit) p
        match inherited
            Ok (Spawned child () () ()) ->
                do
                    waited <- proc.wait child
                    terminal.print_line ("then " ++ debug waited) term
            Err e                       -> terminal.print_line (files.describe e) term
        pure Success
