module own_param

# `own` marks generic parameters that may receive a resource (#545).

import std.files
import std.files (Fs, File)
import std.io (Io)

fn keep x -> y : x~a, y~a
    x

fn keep_owned x -> y : x~own a, y~a
    x

fn twice_owned x -> p : x~own a, p~(a, a)
    (x, x)

fn generic_without_own f -> r : f~File, r~Io Unit
    close (keep f)

fn generic_with_own f -> r : f~File, r~Io Unit
    close (keep_owned f)

fn implied f -> r : f~own File, r~Io Unit
    close f

fn pointless n -> m : n~own Nat, m~Nat
    n

# A function type whose parameter is a resource takes it exactly once.
fn call_once k f -> r : k~(File -> Io Unit), f~File, r~Io Unit
    k f

fn closer f -> r : f~File, r~Io Unit
    call_once close f

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
