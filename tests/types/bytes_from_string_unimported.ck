module bytes_from_string_unimported

# A `String` where `Bytes` is wanted, in a module that doesn't import
# `std.string`: the `help:` says to import it.

fn take b -> r : b~Bytes, r~Nat
    0

fn by_local s -> r : s~String, r~Nat
    take s
