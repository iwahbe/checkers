module closed_lemma_false_debug_clauses

# A false lemma comparing what a type's own `Debug` gives, for a type
# with a class clause in its header: computed when compiling, as when the
# program runs.

import std.string (Debug, debug)

record Box a : Ord a
    x~a

instance Debug (Box a)
    fn debug b
        if le b.x b.x then "<" ++ Debug.debug b.x ++ ">" else "?"

fn shown x -> s : x~a, s~String
    debug x

lemma shown_uses_own_debug
    ensures shown [Box 3] == "[<4>]"
