module axiom_list_from

# `from` gives the characters of a string, whose bytes are UTF-8: what it
# promises isn't known of other bytes.
import std.collection.list (from)
import std.string (valid_utf8)

# Not at the byte 128, which isn't UTF-8.
lemma wrong b : b~Bytes
    ensures if valid_utf8 b then len (from (String b)) >= 0 else b != b"\x80"
