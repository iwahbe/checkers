module action_run_twice

# An action that holds a resource (here, a file it closes) is run exactly
# once: whether it comes from calling a closure, or from a function given
# one, binding it and running it twice is E0401.

import std.files (File)
import std.files
import std.io (Io)

fn run f -> r : f~own (Unit -> Io Unit), r~Io Unit
    f ()

fn bad file -> r : file~File, r~Io Unit
    let k = \_ -> close file
    let act = k ()
    do
        act
        act

fn bad_run file -> r : file~File, r~Io Unit
    let act = run (\_ -> close file)
    do
        act
        act

fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
