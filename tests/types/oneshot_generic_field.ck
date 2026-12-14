module oneshot_generic_field

# A closure that uses a resource is a resource, of type `own (Unit -> a)`.
# A record field of a generic function type, `Unit -> a`, may be called any
# number of times, whatever `a` is, so it can't hold one: stored there, the
# closure could be called twice, or never. A field declared
# `own (Unit -> a)` can hold one, and then the record is a resource.

import std.files (File)
import std.files
import std.io (Io)

record Later a
    run~(Unit -> a)

fn twice file -> r : file~File, r~Io Unit
    let later = Later (\_ -> close file)
    do
        later.run ()
        later.run ()

fn never file -> r : file~File, r~Unit
    let later = Later (\_ -> close file)
    ()

fn owned x -> r : x~own a, r~a
    let later = Later (\_ -> x)
    later.run ()

record Once a
    run~own (Unit -> a)

# Called exactly once: no error.
fn once file -> r : file~File, r~Io Unit
    let later = Once (\_ -> close file)
    match later
        Once run -> run ()

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
