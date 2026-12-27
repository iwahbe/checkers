module resource_class_type_grows

import std.files (File)

# A type that holds itself at ever larger types, whose field's type each
# instance gives: which instances those are isn't followed, so one of them
# may give a resource, as `Wrap`'s does here.

class Opens t
    type Opened

instance Opens Int
    type Opened = Int

enum Wrap a : a~Type
    Wrap x : x~a

instance Opens (Wrap a)
    type Opened = File

enum Grow s : Opens s
    Here e    : e~Opens.Opened s
    Next next : next~Grow (Wrap s)

# E0401.
fn twice g -> r : g~Grow Int, r~(Grow Int, Grow Int)
    (g, g)
