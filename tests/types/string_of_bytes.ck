# What the prover knows of a string's bytes is what UTF-8 says: the string
# with the bytes given, and no string where they are not UTF-8.
module string_of_bytes

lemma string_0 s : s~String, s.bytes == b""
    ensures s == "" and len s == 0

lemma string_1 s : s~String, s.bytes == b"a"
    ensures s == "a" and len s == 1

lemma string_2 s : s~String, s.bytes == b"\x7F"
    ensures s == "\u{7f}" and len s == 1

lemma none_3 s : s~String, s.bytes == b"\x80"
    ensures False

lemma string_4 s : s~String, s.bytes == b"\xC2\x80"
    ensures s == "\u{80}" and len s == 1

lemma none_5 s : s~String, s.bytes == b"\xC1\x80"
    ensures False

lemma none_6 s : s~String, s.bytes == b"\xC2"
    ensures False

lemma none_7 s : s~String, s.bytes == b"\xC2\xC2"
    ensures False

lemma string_8 s : s~String, s.bytes == b"a\xDF\xBFb"
    ensures s == "a\u{7ff}b" and len s == 3

lemma none_9 s : s~String, s.bytes == b"\xDF\xBF\x80"
    ensures False

lemma string_10 s : s~String, s.bytes == b"\xE0\xA0\x80"
    ensures s == "\u{800}" and len s == 1

lemma none_11 s : s~String, s.bytes == b"\xE0\x9F\xBF"
    ensures False

lemma string_12 s : s~String, s.bytes == b"\xED\x9F\xBF"
    ensures s == "\u{d7ff}" and len s == 1

lemma none_13 s : s~String, s.bytes == b"\xED\xA0\x80"
    ensures False

lemma string_14 s : s~String, s.bytes == b"\xEF\xBF\xBF"
    ensures s == "\u{ffff}" and len s == 1

lemma none_15 s : s~String, s.bytes == b"\xE1\x80"
    ensures False

lemma none_16 s : s~String, s.bytes == b"\xE1\x80\x80\x80"
    ensures False

lemma string_17 s : s~String, s.bytes == b"\xF0\x90\x80\x80"
    ensures s == "\u{10000}" and len s == 1

lemma none_18 s : s~String, s.bytes == b"\xF0\x8F\x80\x80"
    ensures False

lemma string_19 s : s~String, s.bytes == b"\xF4\x8F\xBF\xBF"
    ensures s == "\u{10ffff}" and len s == 1

lemma none_20 s : s~String, s.bytes == b"\xF4\x90\x80\x80"
    ensures False

lemma none_21 s : s~String, s.bytes == b"\xF5\x80\x80\x80"
    ensures False

lemma none_22 s : s~String, s.bytes == b"\xF1\x80\x80\x80\x80"
    ensures False

lemma none_23 s : s~String, s.bytes == b"\xF1\x80\x80a"
    ensures False
