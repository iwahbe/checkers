# bytes.ck — immutable byte strings.
module std.bytes

import std.core (Bool, Nat)
import std.seq (len)
import std.collection.list (List)
import std.collection.array (Bytes)
# The bytes from `i` up to (not including) `j`, and what the prover knows
# of them: `std.collection.array`'s, as `Bytes` is an array of bytes.
export import std.collection.array (slice, slice_at, slice_append, slice_join)

# Whether `word` occurs in `src` starting at `i`; if it does, it fits.
export fn matches_at src i word -> r : src~Bytes, i~Nat, word~Bytes, r~Bool,
                                       r implies i + len word <= len src
    __builtin

# The byte strings one after another, in time linear in the result.
export fn concat parts -> r : parts~List Bytes, r~Bytes
    __builtin

# The prover sees only lengths in `concat`'s signature; these axioms say
# which bytes it gives.

# No parts make no bytes.
export lemma concat_nil
    ensures concat [] == b""
    proof
        __builtin

# The parts joined are the first part, then the rest joined.
export lemma concat_cons x xs : x~Bytes, xs~List Bytes
    ensures concat (x :: xs) == x ++ concat xs
    proof
        __builtin

# The axioms on a few byte strings, against the builtin itself.
check concat [] == b"" and concat [b"ab", b"", b"c"] == b"ab" ++ concat [b"", b"c"]

# Two byte strings are equal when their lengths are and so are their bytes.
export lemma ext xs ys : xs~Bytes, ys~Bytes, len xs == len ys,
                         same: forall k : k~Nat, k < len xs, xs[k] == ys[k]
    ensures xs == ys
