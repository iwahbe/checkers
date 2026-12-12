# What the note on a failed proof says the prover knows of a function it
# can't see into follows from how the function is translated: a builtin
# translated exactly gets no note, one with postconditions is known by
# them, and one without by its type alone.
module prover_knows

import std.bag
import std.collection.list
import std.bytes
import std.string
import std.utf8

# `string.bytes` is translated exactly: a counterexample, no note.
lemma by_bytes s : s~String
    ensures len (string.bytes s) == len s.bytes + 1
    proof
        auto

# So is `utf8.encode`.
lemma by_encode s : s~String
    ensures len (utf8.encode s) == len s.bytes + 1
    proof
        auto

# So is `bytes.matches_at`.
lemma by_matches_at src w : src~Bytes, w~Bytes
    ensures bytes.matches_at src 0 w
    proof
        auto

# And `bag.count` on `list.bag`.
lemma by_bag xs : xs~List Int
    ensures bag.count 0 (list.bag xs) == 1
    proof
        auto

# An exactly translated builtin doesn't hide a sealed one after it.
lemma by_bytes_slice s : s~String, len s.bytes >= 2
    ensures bytes.slice (string.bytes s) 0 1 == b"a"
    proof
        auto

# `bytes.slice` promises its result's length, and nothing else.
lemma by_slice b : b~Bytes, len b >= 2
    ensures bytes.slice b 0 1 == b"a"
    proof
        auto

# `valid_utf8` promises nothing beyond its type.
lemma by_valid b : b~Bytes
    ensures valid_utf8 b
    proof
        auto
