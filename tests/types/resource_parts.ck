# Using part of a value that holds a resource (#647): reading a field or
# indexing uses the whole value, so it may not drop another part that holds
# one (E0406, E0407); a guard can't use an arm's resource (E0408).
module resource_parts

import std.files
import std.files (File)
import std.io (Io)

record One
    out~File
    lines~Nat

record Two
    a~File
    b~File

fn plain t -> m : t~One, m~Nat
    t.lines

fn one_of_two t -> r : t~Two, r~Io Unit
    close t.a

fn replaced t f -> r : t~One, f~File, r~One
    One f t.lines

fn indexed a -> r : a~Array File, len a > 0, r~Io Unit
    close a[0]

# Fine: nothing else holds a resource, and `match` takes a record apart.
fn only t -> r : t~One, r~Io Unit
    close t.out

fn apart t -> r : t~Two, r~Io Unit
    match t
        Two a b ->
            do
                close a
                close b

# Specifications read fields freely: they use nothing.
fn counted t -> r : t~One, r~Io (n~Nat, n == t.lines)
    match t
        One out n ->
            do
                close out
                pure n

# A tuple is taken apart once, whatever its parts.
fn pair p -> r : p~(File, File), r~Io Unit
    let (a, b) = p
    do
        close a
        close b

fn half p -> r : p~(File, Nat), r~Io Unit
    let (a, _) = p
    close a

# A guard before a resource's arm: when it's false, the next arm has the
# resource, unused.
fn checked f n -> r : f~File, n~Nat, r~Io Unit
    match f
        g if n > 2 -> close g
        g -> close g

# `ready` takes the file: a guard can't give it the arm's.
fn guarded f ready -> r : f~File, ready~(File -> Bool), r~Io Unit
    match f
        g if ready g -> close g
        g -> close g

# A closure can't capture a resource: it may run any number of times, or
# never.
fn captured f -> r : f~File, r~Io Unit
    let close_it = \u -> close f
    pure ()

# One error for reading a field and then using the record.
fn then_whole t -> r : t~One, r~One
    let n = t.lines
    t

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
