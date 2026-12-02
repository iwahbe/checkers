module oneshot_join

# A list of functions holds one to call exactly once if any of its elements
# is one, whatever comes first: then the list is a resource. So does the
# value of an `if` if a branch is one, as a `do` block's line too.

import std.files (File)
import std.files
import std.io (Io)

fn later_dropped file -> r : file~File, r~Io Unit
    let ks = [\_ -> pure (), \_ -> close file]
    pure ()

fn later_kept file -> r : file~File, r~Io Unit
    match [\_ -> pure (), \_ -> close file]
        [a, b] ->
            do
                a ()
                b ()
        others -> run_all others

fn run_all ks -> r : ks~List (own (Unit -> Io Unit)), r~Io Unit
    match ks
        []        -> pure ()
        k :: rest ->
            do
                k ()
                run_all rest

fn branch_later file c -> r : file~File, c~Bool, r~Io Unit
    do
        j <- if c then done file else pure (\_ -> close file)
        j ()

fn branch_later_twice file c -> r : file~File, c~Bool, r~Io Unit
    do
        j <- if c then done file else pure (\_ -> close file)
        j ()
        j ()

fn done file -> k : file~File, k~Io (Unit -> Io Unit)
    do
        close file
        pure ignore

fn ignore u -> r : u~Unit, r~Io Unit
    pure ()

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
