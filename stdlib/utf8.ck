# utf8.ck — UTF-8 encoding and decoding.
module std.utf8

import std.core (Char, Nat, Option, Some)
import std.seq (len)
import std.collection.array (Bytes)
import std.string (String)
import std.string

# The character whose UTF-8 encoding starts at `k`, and where it ends:
# after `k` (decoding advances) and within `src`. `None` if the bytes there
# aren't one (or `k` is the end).
export fn decode_at src k -> r : src~Bytes, k~Nat, k <= len src,
                                 r~Option (Char, (stop~Nat, k < stop, stop <= len src))
    __builtin

# The string's UTF-8 bytes (the same as `string.bytes`).
export fn encode s -> b : s~String, b~Bytes
    __builtin

# The prover is told what the bytes of `a ++ b` are (§7.3), so this is
# immediate.
export lemma encode_append a b : a~String, b~String
    ensures encode (a ++ b) == encode a ++ encode b
    proof
        auto

# Decoding a character's own bytes gives it back.
export lemma decode_from_char c pre post : c~Char, pre~Bytes, post~Bytes
    let src = pre ++ string.bytes (string.from_char c) ++ post
    ensures decode_at src (len pre) == Some (c, len pre + len (string.bytes (string.from_char c)))
    proof
        __builtin

# The axiom on a few characters, against the builtins themselves.
fn decoded src k -> r : src~Bytes, k~Nat, k <= len src, r~Option (Char, Nat)
    decode_at src k

lemma decoded_three_byte_char
    ensures decoded (b"x" ++ string.bytes (string.from_char c'€') ++ b"\x80") 1 == Some (c'€', 4)
lemma decoded_four_byte_char
    ensures decoded (string.bytes (string.from_char c'😀')) 0 == Some (c'😀', 4)
