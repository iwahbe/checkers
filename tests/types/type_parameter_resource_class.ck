# The function that a call of a class's function runs says what a type
# parameter may be. An instance passed to a function brings in its own.
module type_parameter_resource_class

import std.files
import std.files (File, Fs, IoError)
import std.io (Io)

class Op t
    fn op x -> r : x~t, r~Int

class Holds t : Op t
    fn held n -> r : n~Int, r~Option t

record Later a
    run~(Unit -> a)

instance Op (Later a)
    fn op x
        0

instance Holds (Later a)
    fn held n
        None

fn by_clause x n -> r : Holds t, x~own t, n~Int, r~(t, Option t)
    (x, Holds.held n)

# Errors.
fn known g -> r : g~(Unit -> Later File), r~Int
    Op.op (g ())

fn passed x -> r : x~Later File, r~(Later File, Option (Later File))
    by_clause x 0

fn each paths fs -> r : paths~List Bytes, fs~Fs, r~Io (List (Result IoError File))
    traverse (\p -> files.open p fs) paths

fn in_do x -> r : x~Option (Unit -> File), r~Option File
    do
        g <- x
        Some (g ())
