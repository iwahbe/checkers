module usage

import std.files
import std.files (File)
import std.io (Io)

fn twice f -> r : f~File, r~Io Unit
    do
        close f
        close f

fn never f -> n : f~File, n~Nat
    0

fn one_branch f b -> r : f~File, b~Bool, r~Io Unit
    if b then close f else pure ()

fn threaded f -> r : f~File, r~Io Unit
    do
        (_, f) <- files.write_line "hi" f
        close f

fn ghostly src -> n : src~ghost Bytes, n~Nat
    len src

fn ghost_ok src n -> m : src~ghost Bytes, n~Nat, n <= len src, m~Nat
    n

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
