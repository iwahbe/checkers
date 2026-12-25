module axiom_string

# A string's bytes are UTF-8: what a call promises of a string isn't known of
# other bytes.
import std.string (valid_utf8)

fn inner s -> r : s~String, r~Int, r > 3
    if valid_utf8 s.bytes then 4 else -1

fn outer s -> r : s~String, r~Int
    inner s

# Not where `b` isn't UTF-8.
lemma wrong b : b~Bytes
    ensures if valid_utf8 b then outer (String b) != -7 else b == b""
