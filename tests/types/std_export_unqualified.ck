# An unknown name used as a value, which a standard library module
# declares: the help imports that declaration, not a module of the same
# name.
module std_export_unqualified

import std.files (Entry, Fs, IoError)
import std.io (Io)

fn by_value dir fs -> r : dir~Bytes, fs~Fs, r~Io (Result IoError (List Entry))
    list dir fs
