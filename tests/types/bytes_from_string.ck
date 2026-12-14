module bytes_from_string

# A `String` where `Bytes` is wanted: the type is shown as written, `Bytes`,
# not the `Array U8` it stands for. A string literal is written as bytes; any
# other string's bytes are `string.bytes`'s.

import std.string

fn take b -> r : b~Bytes, r~Nat
    0

fn by_literal -> r : r~Nat
    take "a"

fn by_local s -> r : s~String, r~Nat
    take s

fn by_call s -> r : s~String, r~Nat
    take (string.concat [s, s])
