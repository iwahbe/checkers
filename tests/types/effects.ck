module effects

import std.system (System, ExitCode)
import std.io (Io)
import std.files
import std.files (File)
import std.cown (Cown, Sched)
import std.future
import std.future (Future)

fn bind_on_authority path fs -> r : path~Bytes, fs~files.Fs, r~Io Nat
    do
        (contents, fs) <- files.read path fs
        pure 0

fn when_needs_cown n sched -> r : n~Nat, sched~Sched, r~Io Unit
    when v = n using sched
        pure v

fn when_ok c sched -> r : c~Cown Nat, sched~Sched, r~Io Unit
    when v = c using sched
        pure (v + 1)

fn fork_join_ok sched -> r : sched~Sched, r~Io Nat
    do
        a <- future.fork sched (pure 1)
        b <- future.fork sched (pure 2)
        (x, y) <- future.join (a, b)
        pure (x + y)

fn not_sched x -> r : x~Nat, r~Io (Future Nat)
    future.fork x (pure 1)
