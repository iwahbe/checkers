# A local named in the help, with a declaration's name.
module named_do_resource

import std.io (Io)
import std.files

fn size -> r : r~Int
    0

fn read path size -> r : path~Bytes, size~files.Fs, r~Io Nat
    do
        (contents, size) <- files.read path size
        pure 0
