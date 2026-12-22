# Arguments are evaluated once, before the call: a resource used up inside
# an argument (`measure f` in `print_line (debug (measure f + 1))`) is used once,
# whatever the outer parameter allows. What can be part of the argument's
# value (a closure over it, a partial application, a call that returns it)
# is still used as often as the parameter allows.
module resources_nested

import std.files
import std.files (File)
import std.terminal
import std.terminal (Term)
import std.string (debug)
import std.io (Io)

fn size f -> n : f~File, n~Io Nat
    do
        close f
        pure 0

fn twice g -> r : g~(Unit -> Io Nat), r~Io Nat
    do
        a <- g ()
        b <- g ()
        pure (a + b)

fn keep f -> r : f~File, r~File
    f

fn both f n -> r : f~File, n~Nat, r~Io Nat
    do
        close f
        pure n

fn twice_on g -> r : g~(Nat -> Io Nat), r~Io Nat
    do
        a <- g 1
        b <- g 2
        pure (a + b)

fn same x -> r : x~a, r~a
    x

# Fine: `f` is used up by `measure`; `print_line` gets a string.
fn deeper f measure term -> r : f~File, measure~(File -> Nat), term~Term, r~Io Unit
    terminal.print_line ("size " ++ debug (measure f + 1)) term

# E0401: the closure may run twice.
fn closure f -> r : f~File, r~Io Nat
    twice (\u -> size f)

# E0401: `keep f` is the file itself, and `same` may copy it.
fn returned f -> r : f~File, r~File
    same (keep f)

# E0401: `both f` is a function holding the file.
fn partial_app f -> r : f~File, r~Io Nat
    twice_on (both f)

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
