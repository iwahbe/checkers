# Behaviours that wait don't hold a thread (#607, §13.8). Four readers each
# wait for a child's output; the children answer only once the writer,
# scheduled after the readers, gives them their input. If a waiting reader
# held its thread, the writer would never run, on one thread or on several.
module waits

import std.future
import std.system (System, ExitCode, Success, Failure, Proc)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.files (File)
import std.proc
import std.proc (Streams, Spawned, Pipe, Inherit, Child)
import std.bytes
import std.string (debug)

# A child `cat`: its input, its output, and the child.
record Kid
    input~File
    output~File
    child~Child

partial fn kids n p -> r : n~Nat, p~Proc, r~Io (List Kid)
    if n == 0
        pure []
    else
        do
            spawned <- proc.spawn b"cat" [] (Streams Pipe Pipe Inherit) p
            match spawned
                Ok (Spawned child i o ()) ->
                    do
                        rest <- kids (n - 1) p
                        pure (Kid i o child :: rest)
                Err _                     -> pure []

partial fn cleanup ks -> r : ks~List Kid, r~Io Unit
    match ks
        []                -> pure ()
        Kid i o c :: rest ->
            do
                files.close i
                files.close o
                proc.wait c
                cleanup rest

# What a reader read, and the child's exit code.
enum Slot
    Read text code : text~Bytes, code~Nat
    Failed

# Read the child's output to its end, then wait for it.
partial fn read out child -> s : out~File, child~Child, s~Io Slot
    do
        (text, out) <- files.read_rest out
        files.close out
        waited <- proc.wait child
        let code = match waited
            Ok n  -> n
            Err _ -> 99
        match text
            Ok t  -> pure (Read t code)
            Err _ -> pure Failed

# Give each child its line, then close its input.
partial fn feed ins n -> r : ins~List File, n~Nat, r~Io Unit
    match ins
        []        -> pure ()
        w :: rest ->
            do
                (_, w) <- files.write_line ("line " ++ debug n) w
                files.close w
                feed rest (n + 1)

# What a slot holds, as text.
fn shown s -> r : s~Slot, r~String
    match s
        Read t code -> bytes.quote t ++ " " ++ debug code
        Failed      -> "failed"

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, proc = p, sched } = sys
    do
        ks <- kids 4 p
        match ks
            [Kid i1 o1 c1, Kid i2 o2 c2, Kid i3 o3 c3, Kid i4 o4 c4] ->
                do
                    a <- future.fork sched (read o1 c1)
                    b <- future.fork sched (read o2 c2)
                    c <- future.fork sched (read o3 c3)
                    d <- future.fork sched (read o4 c4)
                    future.fork sched (feed [i1, i2, i3, i4] 1)
                    (x, y, z, w) <- future.join (a, b, c, d)
                    terminal.print_line (shown x) term
                    terminal.print_line (shown y) term
                    terminal.print_line (shown z) term
                    terminal.print_line (shown w) term
                    pure Success
            other                                                    ->
                do
                    cleanup other
                    failed term

fn failed term -> r : term~Term, r~Io ExitCode
    do
        terminal.eprint_line "could not start the children" term
        pure (Failure 1)
