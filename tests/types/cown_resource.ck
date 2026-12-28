# A cown can't hold a resource (#643 k): its handle can be shared, so
# nothing would make sure what it holds is closed. Neither can an actor's
# state, which is a cown's. A resource stays with one owner.
module cown_resource

import std.files
import std.files (File)
import std.cown
import std.cown (Cown, Sched)
import std.actor
import std.actor (Actor)
import std.io (Io)

fn direct f s -> c : f~File, s~Sched, c~Io (Cown File)
    cown.new f s

record Job
    out~File
    lines~Nat

fn inside f s -> c : f~File, s~Sched, c~Io (Cown Job)
    cown.new (Job f 0) s

fn generic v s -> c : v~own a, s~Sched, c~Io (Cown a)
    cown.new v s

fn state f s -> a : f~File, s~Sched, a~Io (Actor (Option File))
    actor.new (Some f) s

# Plain state is fine; the resource is used by its one owner.
fn counts f s -> c : f~File, s~Sched, c~Io (Cown Nat)
    do
        close f
        cown.new 0 s

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
