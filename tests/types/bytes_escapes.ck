module bytes_escapes

import std.string

# A bytes literal takes a string's escapes, plus `\xNN` for any byte: `\u{…}`
# is the character's UTF-8 bytes whatever its value, as in a string.

lemma unicode_escape_utf8
    ensures b"\u{e9}" == b"\xc3\xa9"
lemma escape_matches_string
    ensures b"\u{e9}" == string.bytes "é"
lemma escape_ascii_byte
    ensures b"\u{7f}" == b"\x7f"
lemma escape_two_byte_char
    ensures b"\u{100}" == b"\xc4\x80"
lemma hex_escape_differs
    ensures b"\xe9" != b"\u{e9}"
