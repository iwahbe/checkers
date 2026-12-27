# A constructor's field whose type is a type parameter the constructor hides
# (`x~a` of `Plain`) may not be given a resource: nothing in the type `Plain`
# would say that its value holds one. A field declared `own` may be, and then
# every value of the type is a resource.
module hidden_resource

import std.files
import std.files (File)
import std.io (Io)

enum Plain
    Plain x : x~a

enum IsFile a : a~Type
    Yes : a == File

enum Proved
    Proved w x : w~IsFile a, x~a

enum Explicit
    Explicit a x : a~Type, x~a

record Con a
    file~File

enum Applied
    Applied f x : f~Type -> Type, x~f Int

# Fine: no resource.
fn no_resource n -> r : n~Int, r~(Plain, Plain)
    let p = Plain n
    (p, p)

# Fine: `x` holds none, though `k`'s type mentions `a` (`mx` isn't `own`).
fn part mx k -> r : mx~Option a, k~own (Option a -> Int), r~(Int, Plain)
    let r = k None
    match mx
        None   -> (r, Plain 0)
        Some x -> (r, Plain x)

fn by_file f -> r : f~File, r~Plain
    Plain f

# At the file, not at the proof that it is one.
fn by_proof f -> r : f~File, r~Proved
    Proved Yes f

fn by_list f -> r : f~File, r~Plain
    Plain [f]

fn by_closure f -> r : f~File, r~Plain
    let k = \_ -> close f
    Plain k

fn by_own x -> r : x~own a, r~Plain
    Plain x

fn by_explicit f -> r : f~File, r~Explicit
    Explicit File f

fn by_equation a w f -> r : a~Type, w~IsFile a, f~File, r~Explicit
    match w
        Yes -> Explicit a f

fn by_constructor c -> r : c~Con Int, r~Applied
    Applied Con c

# Close `f`, whatever closing gives.
fn close f -> r : f~File, r~Io Unit
    do
        files.close f
        pure ()
