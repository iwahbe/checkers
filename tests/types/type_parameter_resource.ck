# A type parameter may be a resource's type if an `own` parameter's type
# mentions it, or if the function can get no value of it: its signature says
# so, not its body.
module type_parameter_resource

import std.files
import std.files (File, Fs)
import std.io (Io)
import type_parameter_resource.lib

record Reader a
    read~(Unit -> a)

record Writer a
    write~(a -> Unit)

type Making a = g~(Unit -> a)

# Get no `a`.
fn only_result n -> r : n~Int, r~Option a
    None

fn only_takes k n -> r : k~(a -> Int), n~Int, r~Option a
    None

# Fine.
fn result_only n -> r : n~Int, r~Option File
    only_result n

fn takes_only n -> r : n~Int, r~Option File
    only_takes (\f -> 0) n

# May get one.
fn from_action act -> r : act~Io a, r~Io Unit
    pure ()

fn from_function g -> r : g~(Unit -> a), r~Int
    0

fn from_fields gs -> r : gs~(Unit -> List (Reader a)), r~Int
    0

fn from_alias g -> r : g~Making a, r~Int
    0

fn from_result n -> r : n~Int, r~Writer a
    Writer (\x -> ())

# Errors.
fn action path fs -> r : path~Bytes, fs~Fs, r~Io Unit
    from_action (files.open path fs)

fn function g -> r : g~(Unit -> File), r~Int
    from_function g

fn fields gs -> r : gs~(Unit -> List (Reader File)), r~Int
    from_fields gs

fn alias g -> r : g~(Unit -> File), r~Int
    from_alias g

fn result n -> r : n~Int, r~Writer File
    from_result n

# As far as another module's signature says, it gives any type.
fn unknown g -> r : g~(Unit -> lib.sealed True), r~Int
    from_function g

# A function used as a value.
fn value n -> r : n~Int, r~((Unit -> File) -> Int)
    from_function
