# A field whose type is computed from a string is shown at the type that
# string gives, not at one of a string whose bytes are its characters' codes.
module string_computed_field

fn pick s -> t : s~String, t~Type
    if s == "é" then Nat else Bool

record Holds
    key~String
    value~pick key

lemma other h : h~Holds, h.key == "\u{c3}\u{a9}"
    ensures False
