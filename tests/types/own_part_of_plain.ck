module own_part_of_plain

# What a parameter declared without `own` holds is no resource, though its
# type mentions a type variable of an `own` parameter's type: `x` may be
# given to `k` as any value may.

import std.files (File)

record Id a
    v~a

fn by_match mx k -> r : mx~Id a, k~own (a -> Id b), r~Id b
    match mx
        Id x -> k x

fn by_let mx k -> r : mx~Id a, k~own (a -> Id b), r~Id b
    let x = mx.v
    k x

# `k` is called exactly once, and the `None` arm never calls it.
fn skips mx k -> r : mx~Option a, k~own (a -> Option b), r~Option b
    match mx
        None   -> None
        Some x -> k x

# A field whose type is a resource is one.
record Holder
    file~File

fn drops h -> r : h~Holder, r~Unit
    match h
        Holder f -> ()
