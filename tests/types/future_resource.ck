# A future of a resource is a resource (#643 l): it must be joined exactly
# once, so a resource made in a behaviour can't be dropped with its future.
module future_resource

import std.files
import std.files (Fs, File, IoError)
import std.cown
import std.cown (Cown, Sched)
import std.future
import std.future (Future)
import std.io (Io)

fn done r -> u : r~Result IoError File, u~Io Unit
    match r
        Ok f  -> close f
        Err _ -> pure ()

partial fn never fs sched -> u : fs~Fs, sched~Sched, u~Io Unit
    do
        a <- future.fork sched (files.open b"a.txt" fs)
        pure ()

partial fn dropped fs sched -> u : fs~Fs, sched~Sched, u~Io Unit
    do
        _ <- future.fork sched (files.open b"a.txt" fs)
        pure ()

partial fn twice fs sched -> u : fs~Fs, sched~Sched, u~Io Unit
    do
        a <- future.fork sched (files.open b"a.txt" fs)
        r <- future.join a
        done r
        r <- future.join a
        done r

fn in_cown f s -> c : f~Future File, s~Sched, c~Io (Cown (Future File))
    cown.new f s

# Joined once: fine. A future of plain values may be dropped.
partial fn once fs sched -> u : fs~Fs, sched~Sched, u~Io Unit
    do
        a <- future.fork sched (files.open b"a.txt" fs)
        r <- future.join a
        done r
        _ <- future.fork sched (pure (1 + 1))
        pure ()

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
