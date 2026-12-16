module bytes_escapes

import std.string

# A bytes literal takes a string's escapes, plus `\xNN` for any byte: `\u{…}`
# is the character's UTF-8 bytes whatever its value, as in a string.

lemma holds
    ensures b"\u{e9}" == b"\xc3\xa9"
lemma string_bytes
    ensures b"\u{e9}" == string.bytes "é"
lemma holds_holds
    ensures b"\u{7f}" == b"\x7f"
lemma holds_2
    ensures b"\u{100}" == b"\xc4\x80"
lemma holds_3
    ensures b"\xe9" != b"\u{e9}"
