module describe_known_instance

# A call of a class's function at a known instance is a call of the
# instance's function: what that function shows must be known when the
# program is compiled.

import std.string (debug)

class Label t
    fn label x -> s : x~t, s~String

record Box a
    v~a

instance Label (Box a)
    fn label x
        debug x.v

fn boxed b x -> s : b~Bool, x~(if b then U8 else Int), s~String
    label (Box x)                               # error E0293

fn known x -> s : x~U8, s~String
    label (Box x)
