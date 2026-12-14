module oneshot

# A closure that uses a resource, made with a lambda or by partly applying
# a function to one, is a resource of type `own (a -> b)`: it must be called
# exactly once. It may be called where it is made, bound with `let` and
# called once, passed to a parameter of type `own (a -> b)`, or returned as
# one. Where a function type without `own` is expected (a parameter, a
# result), or called twice or never, it is E0401.

import std.files (File)
import std.files
import std.io (Io)

fn run f -> r : f~own (Unit -> Io Unit), r~Io Unit
    f ()

fn run_twice f -> r : f~own (Unit -> Io Unit), r~Io Unit
    do
        f ()
        f ()

fn many f -> r : f~(Unit -> Io Unit), r~Io Unit
    f ()

fn ok1 file -> r : file~File, r~Io Unit
    run (\_ -> close file)

fn ok2 file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    k ()

fn ok3 file -> r : file~File, r~Io Unit
    (\_ -> close file) ()

fn ok4 file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    run k

fn bad1 file -> r : file~File, r~Io Unit
    many (\_ -> close file)

fn bad2 file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    do
        k ()
        k ()

fn bad3 file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    pure ()

fn bad4 file -> k : file~File, k~(Unit -> Io Unit)
    \_ -> close file

fn bad5 file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    many k

fn close_with f n -> r : f~File, n~Int, r~Io Unit
    close f

fn partial_twice file -> r : file~File, r~Io Unit
    let k = close_with file
    do
        k 1
        k 2

fn mk file -> k : file~File, k~(Int -> Io Unit)
    close_with file

fn once file -> r : file~File, r~Io Unit
    let k = close_with file
    k 1

fn direct file -> r : file~File, r~Io Unit
    close_with file 1

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
