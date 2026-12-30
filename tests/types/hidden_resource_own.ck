# A field declared `own` at a type parameter its constructor hides may hold a
# resource, so every value of the type is one: used exactly once, and so is
# what a `match` takes out of it.
module hidden_resource_own

import std.cown
import std.cown (Cown, Sched)
import std.files
import std.files (File)
import std.io (Io)

enum Any
    Any x : x~own a

record Named
    name~Int
    value~own a

enum IsFile a : a~Type
    Yes : a == File

enum Proved
    Proved w x : w~IsFile a, x~own a

# Fine: used once.
fn moved f -> r : f~File, r~Any
    let v = Any f
    match v
        Any x -> Any x

fn apply k x -> r : k~own (x~own a -> b), x~own a, r~b
    k x

fn as_value f -> r : f~File, r~Any
    apply Any f

fn closed v -> r : v~Proved, r~Io Unit
    match v
        Proved Yes f ->
            do
                files.close f
                pure ()

# Errors.
fn dropped f -> r : f~File, r~Int
    let v = Any f
    0

fn copied v -> r : v~Any, r~(Any, Any)
    (v, v)

fn part_dropped v -> r : v~Any, r~Int
    match v
        Any x -> 0

fn part_ignored v -> r : v~Any, r~Int
    match v
        Any _ -> 0

fn part_copied v -> r : v~Any, r~(Any, Any)
    match v
        Any x -> (Any x, Any x)

fn rest_dropped v -> r : v~Named, r~Int
    v.name

fn field_dropped v -> r : v~Named, r~Int
    let x = v.value
    0

fn in_cown f s -> c : f~File, s~Sched, c~Io (Cown Any)
    cown.new (Any f) s
