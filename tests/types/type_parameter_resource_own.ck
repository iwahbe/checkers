# An `own` parameter's type says that a type parameter may be a resource's.
# Its other parameters are still given none.
module type_parameter_resource_own

import std.files
import std.files (File, Fs)
import std.io (Io)

fn first x other -> r : x~own a, other~Option a, r~a
    x

fn run act -> r : act~own (Io a), r~Io a
    act

# Fine.
fn none f -> r : f~File, r~File
    first f None

fn block path fs -> r : path~Bytes, fs~Fs, r~Io Unit
    do
        opened <- run (files.open path fs)
        match opened
            Ok f  ->
                do
                    files.close f
                    pure ()
            Err _ -> pure ()

fn count xs -> r : xs~List a, r~Int
    match xs
        []     -> 0
        _ :: t -> 1 + count t

fn counted x xs -> r : x~own a, xs~List a, r~(a, Int)
    (x, count xs)

# Errors.
fn some f g -> r : f~File, g~(Unit -> Option File), r~File
    first f (g ())

fn twice act -> r : act~Io a, r~Io (a, a)
    do
        x <- act
        pure (x, x)

fn may_be x act -> r : x~own a, act~Io a, r~(a, Io (a, a))
    (x, twice act)
