# proc.ck — running other programs (SPEC §8.1, §8.4).
module std.proc

import std.core (Nat, Result, Unit)
import std.collection.list (List)
import std.collection.array (Bytes)
import std.io (Io)
import std.system (Proc)
import std.files (IoError, File)

# Run `program` with `args`, each given to the operating system as its bytes
# are, sharing this program's standard input, output
# and error, and wait for it: its exit code (128 + the signal, if a signal
# ended it). A `program` without a `/` is looked up on `PATH`.
export fn exec program args p -> r : program~Bytes, args~List Bytes, p~Proc, r~Io (Result IoError Nat)
    __builtin

# `p`, starting programs with the environment variables `vars` set, each a
# name and its value, besides those they would get from `p`: this program's,
# and any `p` sets already. Of two values for one name, the later is set.
# Nothing runs, and nothing outside the program is touched.
export fn with_env vars p -> r : vars~List (Bytes, Bytes), p~Proc, r~Proc
    __builtin

# What a child finished with.
export record Output
    code~Nat
    stdout~Bytes
    stderr~Bytes

# Run `program` with `input` as its standard input, and wait for it: its exit
# code and everything it wrote. Its input is written while its output is
# read, so a child that fills a pipe can't stall.
export fn run program args input p -> r : program~Bytes, args~List Bytes, input~Bytes, p~Proc,
                                          r~Io (Result IoError Output)
    __builtin

# A running child: a resource, so it must be waited for.
export abstract enum Child
    __resource

# What a child's standard stream is connected to.
export enum Stream
    Inherit
    Pipe
    Discard

# What each of a child's standard streams is connected to.
export record Streams
    stdin~Stream
    stdout~Stream
    stderr~Stream

# What this program gets for a stream: its end of the pipe if the stream is
# piped, nothing otherwise.
export transparent fn pipe_end s -> t : s~Stream, t~Type
    match s
        Pipe -> File
        _    -> Unit

# A started child, with a `File` for each stream asked for as a `Pipe`.
export record Spawned ss : ss~Streams
    child~Child
    stdin~pipe_end ss.stdin
    stdout~pipe_end ss.stdout
    stderr~pipe_end ss.stderr

# Start `program`; `Inherit` shares this program's stream, `Discard` connects
# the stream to nothing.
export fn spawn program args ss p -> r : program~Bytes, args~List Bytes, ss~Streams, p~Proc,
                                         r~Io (Result IoError (Spawned ss))
    __builtin

# A way to end the child from anywhere: a `Killer` is an ordinary value, so
# it can be kept or handed to other behaviours while the `Child` is used.
export abstract enum Killer

# A `Killer` for the child, and the child back.
export fn killer c -> r : c~Child, r~Io (Child, Killer)
    __builtin

# End the child now (SIGKILL), if it hasn't ended and been waited for; it
# still must be waited for. Nothing happens if it has.
export fn kill k -> r : k~Killer, r~Io Unit
    __builtin

# Wait for the child to finish: its exit code (128 + the signal, if a signal
# ended it). Close the pipe to its standard input first, or a child reading
# it may never finish.
export fn wait c -> r : c~Child, r~Io (Result IoError Nat)
    __builtin
