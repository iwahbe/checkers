# bytes.ck — immutable byte strings.
module std.bytes

import std.core (Bool, Char, Nat, U8)
import std.seq (len)
import std.collection.list (List)
import std.collection.array (Bytes)
import std.string (String)
import std.string

# Whether `word` occurs in `src` starting at `i`; if it does, it fits.
export fn matches_at src i word -> r : src~Bytes, i~Nat, word~Bytes, r~Bool,
                                       r implies i + len word <= len src
    __builtin

# The bytes from `i` up to (not including) `j`.
export fn slice src i j -> r : src~Bytes, i~Nat, j~Nat, i <= j, j <= len src,
                               r~Bytes, len r == j - i
    __builtin

# The byte strings one after another, in time linear in the result.
export fn concat parts -> r : parts~List Bytes, r~Bytes
    __builtin

# The prover sees only lengths in the signatures above; these axioms say
# which bytes `slice` and `concat` give.

# Byte `k` of a slice is byte `i + k` of the source.
export lemma slice_at src i j k : src~Bytes, i~Nat, j~Nat, i <= j, j <= len src, k~Nat, k < j - i
    ensures (slice src i j)[k] == src[i + k]
    proof
        __builtin

# Slicing out the middle of three byte strings gives the middle one.
export lemma slice_append pre mid post : pre~Bytes, mid~Bytes, post~Bytes
    ensures slice (pre ++ mid ++ post) (len pre) (len pre + len mid) == mid
    proof
        __builtin

# No parts make no bytes.
export lemma concat_nil
    ensures concat [] == b""

# The parts joined are the first part, then the rest joined.
export lemma concat_cons x xs : x~Bytes, xs~List Bytes
    ensures concat (x :: xs) == x ++ concat xs
    proof
        __builtin

# The axioms on a few byte strings, against the builtins themselves.
lemma slice_picks_range
    ensures slice b"abcde" 1 4 == b"bcd" and (slice b"abcde" 1 4)[2] == b"abcde"[3]
lemma slice_across_pieces
    ensures slice (b"ab" ++ b"cde" ++ b"f") 2 5 == b"cde" and slice b"" 0 0 == b""
lemma concat_joins_bytes
    ensures concat [] == b"" and concat [b"ab", b"", b"c"] == b"ab" ++ concat [b"", b"c"]

# Two byte strings are equal when their lengths are and so are their bytes.
export lemma ext xs ys : xs~Bytes, ys~Bytes, len xs == len ys,
                         same: forall k : k~Nat, k < len xs, xs[k] == ys[k]
    ensures xs == ys

# Byte `m` of two slices side by side is byte `m` of the slice spanning both.
lemma join_at src i j k : src~Bytes, i~Nat, j~Nat, k~Nat, i <= j, j <= k, k <= len src
    ensures forall m : m~Nat, m < k - i, (slice src i j ++ slice src j k)[m] == (slice src i k)[m]
    proof
        have slice_at src i k m
        if m < j - i
            have slice_at src i j m
        else
            have slice_at src j k (m - (j - i))

# Two slices side by side make the slice spanning both.
export lemma slice_join src i j k : src~Bytes, i~Nat, j~Nat, k~Nat, i <= j, j <= k, k <= len src
    ensures slice src i j ++ slice src j k == slice src i k
    proof
        have join_at src i j k

# `b` as a literal, `b"…"`: `"`, `\` and each byte that isn't a printable
# ASCII character escaped, so that reading it back gives the same bytes.
# (`debug b` gives the bytes' numbers, `[104, 105]`.)
export fn quote b -> s : b~Bytes, s~String, len s >= len b + 3
    "b\"" ++ escaped_from b 0 ++ "\""

# The bytes of `src` from `i` on, as they are written inside a literal.
fn escaped_from src i -> s : src~Bytes, i~Nat, i <= len src, s~String, len s >= len src - i
    decreasing len src - i
    if i == len src then "" else escaped src[i] ++ escaped_from src (i + 1)

# One byte as it is written inside a literal.
fn escaped b -> s : b~U8, s~String, len s >= 1
    if b == c'"'
        "\\\""
    else if b == c'\\'
        "\\\\"
    else if b == c'\n'
        "\\n"
    else if b == c'\r'
        "\\r"
    else if b == c'\t'
        "\\t"
    else if 0x20 <= b and b < 0x7F
        have string.from_char_bytes b
        string.from_char b
    else
        "\\x" ++ string.from_char (hex_digit (b / 16)) ++ string.from_char (hex_digit (b % 16))

# A digit in base 16, in lower case.
fn hex_digit n -> c : n~Nat, n < 16, c~Char
    if n < 10 then c'0' + n else c'a' + (n - 10)

lemma quote_printable
    ensures quote b"" == "b\"\"" and quote b"GET /" == "b\"GET /\""
lemma quote_escapes
    ensures quote b"\"\\\n\r\t\x00\x7f\xe9" == "b\"\\\"\\\\\\n\\r\\t\\x00\\x7f\\xe9\""
