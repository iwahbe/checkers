module resource_class_type_grows

import std.files (File)

# A type that holds itself at ever larger types, whose field's type each
# instance gives: which instances those are isn't followed, so it holds a
# resource where a type they are for is one.

class Opens t
    type Opened

instance Opens Int
    type Opened = Int

instance Opens File
    type Opened = Int

enum Wrap a : a~Type
    Wrap x : x~a

instance Opens (Wrap a)
    type Opened = a

enum Grow s : Opens s
    Here e    : e~Opens.Opened s
    Next next : next~Grow (Wrap s)

# Fine.
fn twice_int g -> r : g~Grow Int, r~(Grow Int, Grow Int)
    (g, g)

# E0401.
fn twice g -> r : g~Grow File, r~(Grow File, Grow File)
    (g, g)
